import Langlands.Endoscopy.Weighted.LieInertiaData

/-! # Integral ambient torus conjugation for the ramified Lie factor -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open LocalDuality TwistedConjugacy ClassFieldTheory.Local GaloisCohomology.Local
open StableOrbit LieOrbitFactor Ramification.Local Nonstandard ConnectedCentreDatum
open groupCohomology Multiplicative
open scoped _root_.CategoryTheory.MonObj TensorProduct

universe u v w r s t l m i j

variable {F E K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [IsGalois F E] [Field K] [Algebra F K] [IsSepClosure F K] [Algebra E K]
  [IsScalarTower F E K] (O : LocalField.TopologicalData F E)
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (D : BasedDatum.{i,j,j})

variable {S : Type v} [Group S] [MulDistribMulAction (K ≃ₐ[F] K) S]
  {V : Type w} [MulAction (K ≃ₐ[F] K) V] [MulAction S V] [SMulDistribClass (K ≃ₐ[F] K) S V]
  {x : MulAction.fixedPoints (K ≃ₐ[F] K) V}
  {d : LieOrbitFactor S x (affinePoints T.toGrp (CommAlgCat.of F K))}
  {hc : Subgroup.center S ≤ isotropy S x}
  {P₀ : Type r} {P : Type s} {B : Type t} {Z : Type l} {C : Type m}
  [CommGroup P₀] [CommGroup P] [CommGroup B] [CommGroup Z] [CommGroup C]
  [MulDistribMulAction (K ≃ₐ[F] K) P₀] [MulDistribMulAction (K ≃ₐ[F] K) P]
  [MulDistribMulAction (K ≃ₐ[F] K) B] [MulDistribMulAction (K ≃ₐ[F] K) Z]
  (L : LieAuxiliaryTori d hc P₀ P B Z C)
  (I : LieInertiaData O T D L)
  (M Q J : Type*) [AddCommGroup M] [CommGroup Q] [Group J]
  [MulDistribMulAction (K ≃ₐ[F] K) Q]

/-- A second unramified torus acting through the same adjoint group as the
pinned torus. Cocharacters lifting the adjoint images may be chosen separately,
without a Galois-equivariant splitting of the lattice map. -/
structure LieAmbientPinning where
  adjoint : S →* J
  kernel : adjoint.ker = Subgroup.center S
  pinned : P →* J
  restrict : ∀ a, pinned (L.i a) = adjoint (L.pin a)
  kill : ∀ z, pinned (L.zp z) = 1
  project : Q →* J
  action : Representation ℤ (E ≃ₐ[F] E) M
  unramified : ∀ (g : inertia O F) b, action g.val b = b
  eval : (unitsRepresentation F E) →+ M →+ Additive Q
  equivariant : ∀ (τ : K ≃ₐ[F] K) z b, τ • (eval z b).toMul =
    (eval ((unitsRepresentation F E).ρ (τ.restrictNormal E) z)
      (action (τ.restrictNormal E) b)).toMul
  lifts : ∀ b : Y D, ∃ m : M, ∀ z g,
    project (eval z (action g m)).toMul = pinned (I.pinEval z (I.pinned g b)).toMul

namespace LieAmbientPinning
variable {O T D L I M Q J} (A : LieAmbientPinning O T D L I M Q J)

/-- Integral geometric points fixed by the absolute Galois group. -/
def fixedUnits : Subgroup Q where
  carrier := {q | q ∈ Subgroup.closure {p | ∃ (z : unitsRepresentation F E) (m : M),
    z ∈ inertiaUnits O ∧ (A.eval z m).toMul = p} ∧ ∀ τ : K ≃ₐ[F] K, τ • q = q}
  one_mem' := ⟨Subgroup.one_mem _, fun _ => smul_one _⟩
  mul_mem' := by
    rintro a b ⟨ha, fa⟩ ⟨hb, fb⟩
    exact ⟨Subgroup.mul_mem _ ha hb, fun τ => by rw [smul_mul', fa, fb]⟩
  inv_mem' := by
    rintro a ⟨ha, fa⟩
    exact ⟨Subgroup.inv_mem _ ha, fun τ => by rw [smul_inv', fa]⟩

section
variable [Fintype (E ≃ₐ[F] E)]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F E] [IsSepClosure F K] in
private theorem fixed {P : Type*} [CommGroup P] [MulDistribMulAction (K ≃ₐ[F] K) P]
    {N : Type*} [AddCommGroup N] (ρ : Representation ℤ (E ≃ₐ[F] E) N)
    (e : (unitsRepresentation F E) →+ N →+ Additive P)
    (he : ∀ (τ : K ≃ₐ[F] K) z b, τ • (e z b).toMul =
      (e ((unitsRepresentation F E).ρ (τ.restrictNormal E) z) (ρ (τ.restrictNormal E) b)).toMul)
    (a : cocycles₂ (unitsRepresentation F E)) (σ : E ≃ₐ[F] E)
    (u : unitsRepresentation F E) (m : N) (hm : ρ σ⁻¹ m = m) (τ : K ≃ₐ[F] K) :
    let q := (inertiaLift (unitsRepresentation F E) a σ ρ e u m).toMul
    τ • q = q := by
  let f := (MulDistribMulAction.toMulEquiv P τ).toMonoidHom.toAdditive
  exact congrArg Additive.toMul (inertiaLift_fixed (unitsRepresentation F E) a σ ρ e u m hm
    (τ.restrictNormal E) f (fun z b => Additive.toMul.injective (he τ z b)))

omit [IsNonarchimedeanLocalField F] [FiniteDimensional F E] [IsSepClosure F K] in
/-- Lift the corrected column itself through the ambient torus. -/
theorem lift_mem [Fintype (inertia O F)] (a : cocycles₂ (unitsRepresentation F E)) (σ : E ≃ₐ[F] E)
    (hσ : σ ∈ inertia O F) (u : unitsRepresentation F E)
    (hu : (∑ t : inertia O F, inertiaColumn (unitsRepresentation F E) a σ u t.val) ∈
      inertiaUnits O) (b : Y D) :
    A.pinned (inertiaLift (unitsRepresentation F E) a σ I.pinned I.pinEval u b).toMul ∈
      A.fixedUnits.map A.project := by
  classical
  obtain ⟨m, hm⟩ := A.lifts b
  let R := unitsRepresentation F E
  let U := Subgroup.closure {p | ∃ (z : R) (n : M), z ∈ inertiaUnits O ∧ (A.eval z n).toMul = p}
  refine ⟨(inertiaLift R a σ A.action A.eval u m).toMul, ⟨?_, ?_⟩, ?_⟩
  · have hmem (z : R) (n : M) (hz : z ∈ inertiaUnits O) : (A.eval z n).toMul ∈ U :=
      Subgroup.subset_closure ⟨z, n, hz, rfl⟩
    exact inertiaLift_mem R a σ A.action A.eval (inertia O F) hσ u m
      (fun t => A.unramified t m) (inertiaUnits O) U.toAddSubgroup (inertiaUnits_stable O)
      hmem hu
  · exact fixed A.action A.eval A.equivariant a σ u m
      (A.unramified ⟨σ⁻¹, (inertia O F).inv_mem hσ⟩ m)
  · unfold inertiaLift
    rw [toMul_sum, toMul_sum]
    induction (Finset.univ : Finset (E ≃ₐ[F] E)) using Finset.induction_on with
    | empty => simp
    | @insert g s hg ih => rw [Finset.prod_insert hg, Finset.prod_insert hg, map_mul,
        map_mul, hm, ih]

end

/-- The nontrivial character is detected by an integral rational element of
the ambient pinned torus. -/
theorem exists_nontrivial (hT : IsTorus T.toGrp)
    (hE : IsSplitTorus (baseChanged F E T).toGrp) (s : fixedDual (torusAction F K T))
    (hχ : d.χ = lieTorusCharacter F K T hT s⁻¹)
    (σ : E ≃ₐ[F] E) (hσ : σ ∈ inertia O F) (w : D.datum.weylGroup)
    (hw : ∀ b, I.twisted σ⁻¹ b = (weylEquiv D w).val.coweightMap b)
    (hr : w ∉ dualRootWeyl D (I.dualPoint s)) :
    ∃ q ∈ A.fixedUnits, ∃ t : adjointLifts (K ≃ₐ[F] K) S,
      A.project q = A.adjoint t.val ∧ d.adjointCharacter hc t ≠ 1 := by
  classical
  let := Fintype.ofFinite (E ≃ₐ[F] E)
  obtain ⟨b, hb⟩ := exists_lieWeylDifference D w (I.dualPoint s) hr
  let U := unitsRepresentation F E
  obtain ⟨α, hα⟩ := (finiteInvariantStatement F E K).2.2.1.exists
  obtain ⟨a, ha⟩ : ∃ a : cocycles₂ U, H2π U a = α :=
    H2_induction_on (A := U) (C := fun c => ∃ a, H2π U a = c) α fun z => ⟨z, rfl⟩
  have haf : IsFiniteFundamentalClass F E K (H2π U a) := ha.symm ▸ hα
  obtain ⟨u, hu⟩ := exists_inertiaColumn_unit O a σ hσ
  let p := (inertiaLift U a σ I.pinned I.pinEval u b).toMul
  let r := (inertiaLift U a σ I.twisted I.twistEval u b).toMul
  have hp : ∀ τ : K ≃ₐ[F] K, τ • p = p := fixed I.pinned I.pinEval I.pinGalois a σ u b
    (I.unramified ⟨σ⁻¹, (inertia O F).inv_mem hσ⟩ b)
  have he : L.p p = L.q r := by
    unfold p r inertiaLift
    rw [toMul_sum, toMul_sum, map_prod, map_prod]
    exact Finset.prod_congr rfl fun _ _ => I.quotient _ _ _
  let V := (A.fixedUnits.map A.project).comap A.pinned
  obtain ⟨t, ⟨v, z, hv, hvz⟩, c, h, hδ, ht⟩ :=
    L.exists_adjointCocycle V p r hp (A.lift_mem a σ hσ u hu b) he
  have hvz' : A.pinned (L.i v * L.zp z) ∈ A.fixedUnits.map A.project := hvz
  rw [map_mul, A.kill, mul_one, A.restrict, hv] at hvz'
  obtain ⟨q, hq, hqt⟩ := hvz'
  have hy : embed D (lieWeylDifference D w b) = I.twisted σ⁻¹ b - b := by
    rw [embed_lieWeylDifference, hw]
  refine ⟨q, hq, t, hqt, ?_⟩
  rw [ht, hχ, lieTorusCharacter_normZero F K T hT s⁻¹ E hE a haf _
    (I.trace_zero σ w hw b) c h (fun τ => L.jInjective
      ((hδ τ).trans (I.twist_defect a σ u b _ hy τ)))]
  exact fun h' => hb ((inv_inv _).symm.trans h')

/-- On every geometric orbit point, including the zero extension away from
the matching class, the same ambient conjugation gives the same multiplier. -/
theorem exists_conjugation [MulAction Q V]
    (act : ∀ (q : Q) (t : S), A.project q = A.adjoint t → ∀ y : V, q • y = t • y)
    (hT : IsTorus T.toGrp)
    (hE : IsSplitTorus (baseChanged F E T).toGrp) (s : fixedDual (torusAction F K T))
    (hχ : d.χ = lieTorusCharacter F K T hT s⁻¹)
    (σ : E ≃ₐ[F] E) (hσ : σ ∈ inertia O F) (w : D.datum.weylGroup)
    (hw : ∀ b, I.twisted σ⁻¹ b = (weylEquiv D w).val.coweightMap b)
    (hr : w ∉ dualRootWeyl D (I.dualPoint s)) :
    ∃ q ∈ A.fixedUnits, ∃ ζ : ℂˣ, ζ ≠ 1 ∧
      ∀ y : V, d.factor (q • y) = (ζ : ℂ) * d.factor y := by
  obtain ⟨q, hq, t, ht, hn⟩ := A.exists_nontrivial hT hE s hχ σ hσ w hw hr
  refine ⟨q, hq, d.adjointCharacter hc t, hn, fun y => ?_⟩
  rw [act q t.val ht, d.factor_adjoint hc t]

end LieAmbientPinning
end Langlands.Endoscopy.Weighted
