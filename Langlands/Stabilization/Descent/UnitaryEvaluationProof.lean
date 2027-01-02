import Langlands.Stabilization.Descent.UnitaryEvaluation
import Langlands.Stabilization.Descent.UnitaryCoefficientProof
import Langlands.Stabilization.Descent.UnitaryEllipticityProof
import Langlands.Stabilization.Descent.UnitaryRationalFibreProof
import Langlands.Stabilization.Descent.DescentComponentsProof
import Langlands.Stabilization.Descent.DescentFixedProof

/-! # The identity summand on the descended unitary test -/

noncomputable section
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Stabilization.Descent

open Global TwistedElliptic TwistedElliptic.Centralizer StableParameters DescentAssembly
open UnitaryOrbit

local instance (C : Chart) (U : C.Levels) :
    MulDistribMulAction (Field.absoluteGaloisGroup ℚ) (C.places U).G :=
  (C.places U).actG

/-- Transport both counts along the specified coordinate, pair and chamber identifications. -/
private theorem transport_counts {A B : Coordinates ℚ} {p : Pair A} {q : Pair B}
    {H : Chambers A} {K : Chambers B} (e : A = B) (ep : HEq p q) (eh : HEq H K)
    (hw : Nat.card (B.central q.mu) = 4) (hf : K.fix q = {1}) :
    Nat.card (A.central p.mu) = 4 ∧ Nat.card (H.fix p) = 1 := by
  cases e
  cases eq_of_heq ep
  cases eq_of_heq eh
  exact ⟨hw, by rw [hf]; exact Nat.card_unique⟩

private theorem volume_index {C : Chart} {m : DescentUniform.Volume} (h : C.atIdentity m) :
    m.G.index = 1 := by
  obtain ⟨e, he⟩ := h
  apply Subgroup.index_eq_one.mpr
  apply top_unique
  intro a _
  apply (he a).mpr
  rw [C.neutralPoints_eq_full, ← C.stablePoints_eq_full]
  exact (e a).property

private theorem cancel_mass (m : DescentUniform.Volume) (hi : m.G.index = 1)
    (ht : m.τ ≠ 0) (a : ℂ) :
    (m.mass : ℂ) * (↑((m.τ * (ZLattice.covolume m.lattice m.μ)⁻¹)⁻¹) * a) = a := by
  have hn : (↑(m.τ * (ZLattice.covolume m.lattice m.μ)⁻¹) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero ht (inv_ne_zero (ZLattice.covolume_ne_zero _ _)))
  rw [DescentUniform.Volume.mass, hi, Nat.cast_one, inv_one, mul_one,
    Complex.ofReal_inv, mul_inv_cancel_left₀ hn]

theorem unitaryEvaluation : UnitaryEvaluationStatement := by
  intro C F x p hx hp M B J H V A D T U R d Y Z L h O₁ E n a
  obtain ⟨-, hunique, -, hret, hsplit⟩ := unitaryCoefficient C F x p hx hp M B J V A D T
  have hbase (z : R) : L.label z = O₁ ↔ z = d := by
    have hz : z.val ∈ T.fibre (L.label z) := by rw [← h.fibre]; exact h.label z
    have hlabel : L.label z = O₁ ↔ z.val ∈ T.fibre O₁ :=
      ⟨fun he => he ▸ hz, fun hm => (hunique z.val).unique hz hm⟩
    refine hlabel.trans ((hret z.val).trans
      ((C.returns_iff_doubleClass C.inclusion C.geomStable_eq_full z.val).trans ?_))
    change (C.places U).D.doubleClass z.val = (C.places U).D.doubleClass (C.places U).D.base ↔ z = d
    rw [← h.base]
    exact ⟨fun he => Subtype.ext (h.representatives.2.2.1 z.property d.property he),
      fun he => by rw [he]⟩
  have hd := (hbase d).mpr rfl
  let e : E := ⟨d, hd⟩
  have he (z : E) : z = e := Subtype.ext ((hbase z.val).mp z.property)
  obtain ⟨-, hfix, -, hw, -⟩ := unitaryEllipticity C F x p hx hp M B H
  obtain ⟨hW, hn⟩ := transport_counts h.coords h.pair h.chambers hw hfix
  have hi : (L.chart d).C.rationalIndex = 1 := by
    have hc := (descentFixed descentComponents Z.chambers Z.p Z.normalized
      (L.chart d).C (L.chart d).L).2.2
    exact Nat.eq_one_of_mul_eq_one_left (hc.trans hn)
  have hg := volume_index h.volume
  have him : ((Y.m d).G.map (L.i d)).index = 1 := by
    rw [Subgroup.index_map_of_injective _ h.injective, hg, one_mul, h.stable]
    exact hi
  have hnum (W : Finset (Place ℚ)) : (((Y.m d).G.map (L.i d)).index : ℂ)⁻¹ *
      (Y.ω (Y.b W d) : ℂ) * Z.unipotent d (Z.f d) = a := by
    simp only [him, h.trivial, Nat.cast_one, inv_one, MonoidHom.one_apply, Units.val_one, one_mul, a]
  refine ⟨hd, Nat.card_eq_one_iff_exists.mpr ⟨e, he⟩, hW, hn, hi, hg, him, hnum, ?_, ?_, ?_⟩
  · intro W
    rw [Fintype.sum_eq_single e (fun z hz => (hz (he z)).elim)]
    simp only [n, hn, Nat.cast_one, inv_one, one_mul, e, Family.Cover.contribution, hg,
      h.trivial, MonoidHom.one_apply, Units.val_one, a]
  · intro W ht hc
    unfold Family.Cover.Comparison at hc
    rw [hc, LinearMap.smul_apply, smul_eq_mul]
    exact cancel_mass _ hg ht a
  · intro f hf
    obtain ⟨W, hW'⟩ := hf.exists
    unfold DescentFinal.Rational.Formula at hW'
    rw [hd] at hW'
    have hcoeff := hW'.trans (hnum W)
    refine ⟨hcoeff, fun hloc => ?_⟩
    rw [(hsplit hloc).2.1, LinearMap.add_apply, hcoeff]

end Langlands.Stabilization.Descent
