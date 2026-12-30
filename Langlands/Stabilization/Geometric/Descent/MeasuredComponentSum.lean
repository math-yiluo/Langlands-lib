import Langlands.Stabilization.Geometric.Descent.SemisimpleLabel

/-! # Finite component sums at arbitrary measured labels -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

namespace JordanSlice.GermTransport

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {U : GeometricTests ζ S}
    {A : DistributionBasis χ S T} {D : DistributionBasis ζ S U}
    {d : LocalDescendant q x k} {J : JordanSlice d χ ζ}
    (R : J.GermTransport A D .ordinary)

/-- In a compatible basis, agreement on matching tests gives the unscaled
sum over exactly one component orbit. -/
theorem lineOrbitSum_of_agrees (i : Q.Index) (t : (Q.component i).points)
    (hc : ConjugationCompatible (d.testValues U) (D.invariantUnipAt k))
    {V : T.space →ₗ[ℂ] ℂ} {a : ↥(D.ΓunipAt k)}
    (ha : AgreesOn (fun f u => J.ambientGerm A .ordinary f = J.descendantGerm D .ordinary u)
      V (D.invariant a.val)) (g : D.Γ → ℂ) :
    R.lineOrbitSum i t V g = d.normalizedRationalOrbit i t hc g a := by
  have he : R.ordinary a = (1 : ℂˣ).val • V := by
    rw [Units.val_one, one_smul]
    exact (AgreesOn.unique_ambient ha (fun _ _ ht => R.transport_eval _ ht) R.exists_test).symm
  have hl (b : ↥(D.ΓunipAt k)) :
      R.lineScalar V b = if b ∈ d.invariantOrbit D a then 1 else 0 := by
    unfold lineScalar
    split
    next h =>
      have hz := R.line_unique hc (f := V) (z := h.choose) (t := 1)
        ⟨b, h.choose_spec⟩ ⟨a, he⟩
      have hb := h.choose_spec
      rw [hz] at hb
      rw [ite_eq_left ((R.ordinary_eq_iff hc b a).mp (hb.trans he.symm)), hz, Units.val_one]
    next h =>
      exact (ite_eq_right (fun hb => h ⟨1, ((R.ordinary_eq_iff hc b a).mpr hb).trans he⟩)).symm
  unfold lineOrbitSum LocalDescendant.normalizedRationalOrbit LocalDescendant.invariantOrbitSum
  congr 1
  let B := (d.invariantOrbit_finite hc a).toFinset
  have hsub : Function.support (fun b => R.lineScalar V b * g b.val) ⊆ (B : Set ↥(D.ΓunipAt k)) := by
    intro b hb
    apply (d.invariantOrbit_finite hc a).mem_toFinset.mpr
    by_contra h
    change R.lineScalar V b * g b.val ≠ 0 at hb
    exact hb (by rw [hl b, ite_eq_right h, zero_mul])
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hl, ite_eq_left ((d.invariantOrbit_finite hc a).mem_toFinset.mp hb), one_mul]

end JordanSlice.GermTransport

namespace MeasuredOrbit

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {K : ∀ i, Levels (G.component i).G} {a : χ.OrbitalClass S}
    {d : RationalFibre q (A.semisimple (A.orbital a))} {p : RationalFibre.BoundedRep K d}
    (X : MeasuredOrbit.{u,v,w,r} p) (e : A.Γ)

theorem exists_line (he : e ∈ A.Γorb)
    (hs : A.semisimple e = A.semisimple (A.orbital a)) :
    ∃ z : ℂˣ, (z : ℂ) • A.invariant e ∈ Set.range X.R.ordinary := by
  obtain ⟨c, rfl⟩ := he
  have hp : (A.orbital c).1 = (A.orbital a).1 :=
    GlobalCentralTorus.Character.part_eq_of_mem (A.liesOver _) (hs.symm ▸ A.liesOver _)
  obtain ⟨M, _⟩ := X.measured.measures c hp hs
  exact ⟨M.scale, M.label, M.scaled.symm⟩

/-- The two coefficients on a single finite component orbit. A common
scalar records the ambient normalization. If no unipotent line maps to the
ambient line, both values are zero. -/
def ComponentSum (x y : ℂ) : Prop :=
  (∃ (s : X.D.Γ → ℂˣ) (hs : X.D.FixesRegular s)
    (hc : ConjugationCompatible ((X.E.localDescendant S).testValues X.U)
      ((X.D.rescale s).invariantUnipAt (X.H.indices S X.l)))
    (b : ↥(X.D.ΓunipAt (X.H.indices S X.l))) (z : ℂˣ),
    (X.R.rescaleDescendant hs).ordinary b = (z : ℂ) • A.invariant e ∧
    x = (z : ℂ) * (X.E.localDescendant S).normalizedRationalOrbit (q.index p.i)
      (rationalPoints.map (q.map p.i) p.s) hc (X.C.rescale s).aEll b ∧
    y = (z : ℂ) * (X.E.localDescendant S).normalizedRationalOrbit (q.index p.i)
      (rationalPoints.map (q.map p.i) p.s) hc (X.C.rescale s).aEndEll b) ∨
    (∀ z : ℂˣ, (z : ℂ) • A.invariant e ∉ Set.range X.R.ordinary) ∧ x = 0 ∧ y = 0

theorem componentSum : X.ComponentSum e (X.atLabel e X.C.aEll) (X.atLabel e X.C.aEndEll) := by
  by_cases hn : ∀ z : ℂˣ, (z : ℂ) • A.invariant e ∉ Set.range X.R.ordinary
  · exact Or.inr ⟨hn, X.R.lineOrbitSum_zero _ _ _ _ hn, X.R.lineOrbitSum_zero _ _ _ _ hn⟩
  push Not at hn
  obtain ⟨t, b, hb⟩ := hn
  obtain ⟨s, _, _, hc, hs, _⟩ := X.measured.normalize
  have he : (X.R.rescaleDescendant hs).ordinary b = ((s b.val * t : ℂˣ) : ℂ) • A.invariant e := by
    rw [X.R.rescaleDescendant_apply hs, hb, smul_smul, Units.val_mul]
  exact Or.inl ⟨s, hs, hc, b, s b.val * t, he,
    JordanSlice.GermTransport.lineOrbitSum_coefficients hs hc he _ _ X.C⟩

theorem componentSum_iff (x y : ℂ) : X.ComponentSum e x y ↔
    x = X.atLabel e X.C.aEll ∧ y = X.atLabel e X.C.aEndEll := by
  constructor
  · rintro (⟨s, hs, hc, b, z, he, hx, hy⟩ | ⟨hn, rfl, rfl⟩)
    · have h := JordanSlice.GermTransport.lineOrbitSum_coefficients hs hc he (q.index p.i)
        (rationalPoints.map (q.map p.i) p.s) X.C
      exact ⟨hx.trans h.1.symm, hy.trans h.2.symm⟩
    exact ⟨(X.R.lineOrbitSum_zero _ _ _ _ hn).symm, (X.R.lineOrbitSum_zero _ _ _ _ hn).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact X.componentSum e

theorem componentSum_of_agrees
    (hc : ConjugationCompatible ((X.E.localDescendant S).testValues X.U)
      (X.D.invariantUnipAt (X.H.indices S X.l)))
    (b : ↥(X.D.ΓunipAt (X.H.indices S X.l)))
    (ha : AgreesOn (fun f u => (p.descendantSlice T.arch X.E).ambientGerm A .ordinary f =
      (p.descendantSlice T.arch X.E).descendantGerm X.D .ordinary u)
      (A.invariant e) (X.D.invariant b.val)) :
    X.ComponentSum e
      ((X.E.localDescendant S).normalizedRationalOrbit (q.index p.i)
        (rationalPoints.map (q.map p.i) p.s) hc X.C.aEll b)
      ((X.E.localDescendant S).normalizedRationalOrbit (q.index p.i)
        (rationalPoints.map (q.map p.i) p.s) hc X.C.aEndEll b) :=
  (X.componentSum_iff e _ _).mpr ⟨(X.R.lineOrbitSum_of_agrees _ _ hc ha _).symm,
    (X.R.lineOrbitSum_of_agrees _ _ hc ha _).symm⟩

end MeasuredOrbit
end Langlands.Stabilization.Geometric.Descent
