import Langlands.Stabilization.Local.GeometricWeights
import Langlands.Stabilization.TwistedElliptic.StableCentralizer
import Langlands.Endoscopy.SimultaneousTransfer.LeviFibers
import Langlands.Endoscopy.SimultaneousTransfer.NormClass
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.Endoscopy.SimultaneousTransfer.TransitionClass
import Langlands.GroupScheme.Torus.MultiplicativeTypeCharacterizationProof

/-! # Rational matching classes and the geometric coefficient -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local
open GroupScheme Endoscopy.SimultaneousTransfer GeometricIndices

universe u v
variable {F : Type u} [Field F] {M H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : M ≅ M} {φ : H ≅ H} {ψ : J ≅ J} {p q : rationalPoints M}

section Transport

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

private theorem adjoint_geom (θ : M ≅ M) (p : rationalPoints M) :
    (bc).map (adjointAt θ p).hom =
      (adjointAt (geometricTwist θ) (baseChangeBasePoint (toAlgebraicClosure F) M p)).hom := by
  rw [adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom]
  rfl

private theorem geometric_square (h : geometricConjugate θ p q) :
    ∃ e : geometricGroup M ≅ geometricGroup M,
      e.inv ≫ (bc).map (adjointAt θ p).hom = (bc).map (adjointAt θ q).hom ≫ e.inv := by
  obtain ⟨x, hx⟩ := h
  refine ⟨((geometricGroup M).innerIso x).symm, ?_⟩
  rw [adjoint_geom, adjoint_geom, ← hx]
  exact (adjointAt_conj _ _ _).symm

private theorem twistedSemisimple_of_square (hp : TwistedSemisimple θ p)
    (e : geometricGroup M ≅ geometricGroup M)
    (he : e.inv ≫ (bc).map (adjointAt θ p).hom = (bc).map (adjointAt θ q).hom ≫ e.inv) :
    TwistedSemisimple θ q := by
  have h : e.hom ≫ (bc).map (adjointAt θ q).hom = (bc).map (adjointAt θ p).hom ≫ e.hom := by
    rw [← Iso.eq_inv_comp, ← Category.assoc, he, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨B, T, b, j, ⟨hb, hj, f, hf⟩, a, c, hba, hjc⟩ := hp
  refine ⟨B, T, b ≫ e.hom, j ≫ e.hom,
    ⟨hb.comp_iso e, hj.comp_iso e, f, by rw [← Category.assoc, hf]⟩, a, c, ?_, ?_⟩
  · rw [Functor.mapIso_hom, Category.assoc, h, ← Category.assoc, ← Functor.mapIso_hom, hba,
      Category.assoc]
  · rw [Functor.mapIso_hom, Category.assoc, h, ← Category.assoc, ← Functor.mapIso_hom, hjc,
      Category.assoc]

private theorem geom_fixed {Z : GroupScheme (Spec (CommRingCat.of F))} {i : Z ⟶ M}
    (hi : (endomorphismFixedSubgroup (adjointAt θ p).hom).IsRepresentedBy i) :
    (endomorphismFixedSubgroup ((bc).map (adjointAt θ p).hom)).IsRepresentedBy ((bc).map i) := by
  rw [FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
  exact hi.baseChange _

set_option maxHeartbeats 800000 in
private theorem regular_of_geometric [CharZero F] (hM : IsConnectedReductive M)
    (m : RegularModel θ p) (h : geometricConjugate θ p q) : Nonempty (RegularModel θ q) := by
  obtain ⟨e, he⟩ := geometric_square h
  let C := TwistedElliptic.Centralizer.full hM θ q
  have hr := (geom_fixed m.represents).comp_iso e
  rw [fixed_comap_inv _ _ _ he] at hr
  let b : (bc).obj C.group ≅ (bc).obj m.Z := (geom_fixed C.represents).isoOfIsRepresentedBy hr
  have comm : IsCommMonObj C.group.X := by
    let Z : CommGroupScheme (Spec (CommRingCat.of F)) := { m.Z with comm := m.commutative }
    let : IsCommMonObj ((bc).obj m.Z).X :=
      ((CommGroupScheme.baseChange (toAlgebraicClosure F)).obj Z).comm
    exact isCommMonObj_of_baseChange _ _ (MultiplicativeTypeCharacterization.isCommMonObj_of_iso b)
  have tor : IsTorus (identityComponent C.group) := by
    let a := algebraMap F (AlgebraicClosure F)
    let c := IdentityComponent.baseChangeIso C.group a ≪≫ IdentityComponent.mapIso b ≪≫
      (IdentityComponent.baseChangeIso m.Z a).symm
    exact IsTorus.of_baseChange (K := AlgebraicClosure F)
      (IsTorus.of_iso c (m.torus.baseChange (K := AlgebraicClosure F)))
  exact ⟨{ semisimple := twistedSemisimple_of_square m.semisimple e he, Z := C.group,
           i := C.hom, represents := C.represents, commutative := comm, torus := tor }⟩

end Transport

section Matching

variable [CharZero F] [IsAffineHom M.X.hom] [IsAffineHom H.X.hom]
  (hM : IsConnectedReductive M) (N : NormData θ φ) (E : Auxiliary φ ψ)
  (δ : Regular ψ) (g : Regular θ) (hg : g.val ∈ N.locus E δ)

include hM hg in
private theorem matches_iff (z : rationalPoints M) :
    z ∈ N.locus E δ ↔ geometricConjugate θ g.val z := by
  have hl := N.locus_eq_fiber normClass E ⟨δ, hg.1⟩
    (baseChangeBasePoint (toAlgebraicClosure F) M g.val) hg.2.2
  change N.locus E δ = _ at hl
  rw [hl]
  exact ⟨fun hz => hz.2, fun hz => ⟨regular_of_geometric hM g.property.some hz, hz⟩⟩

include hM hg in
private def rowTransversal (R : N.Representatives E δ) : StableRepresentatives θ g where
  reps := R.reps
  stable p hp := (matches_iff hM N E δ g hg _).mp (R.classes.mem ⟨p, hp⟩)
  covers y hy := by
    obtain ⟨z, x, _, hx⟩ := R.classes.covers y ((matches_iff hM N E δ g hg _).mpr hy)
    exact ⟨z.val, z.property, x, hx⟩
  unique p hp q hq x hx :=
    congrArg Subtype.val (R.classes.separates ⟨p, hp⟩ ⟨q, hq⟩ ⟨x, trivial, hx⟩)

end Matching

private theorem matchingClasses : MatchingClasses.{u} := by
  intro F _ _ M H J _ _ θ φ ψ hM N E δ g hg
  refine ⟨matches_iff hM N E δ g hg, fun R => ?_⟩
  let T := rowTransversal hM N E δ g hg R
  exact ⟨⟨T, rfl⟩, finiteX T, k_eq_card T⟩

private theorem distribute {o r v' c n : ℝ} (t q : ℝ) (ho : o ≠ 0) (hr : r ≠ 0)
    (hv : v' ≠ 0) (hc : c ≠ 0) (hn : n ≠ 0) :
    (o⁻¹ * r * v'⁻¹ * t * n⁻¹ * (c * q)) * o * r⁻¹ * v' / n =
      t * (c / n) ^ 2 * (q / c) := by
  field_simp

attribute [local instance] GeometricIndices.pointTopology GeometricIndices.pointMeasurable
  GeometricIndices.pointBorel GeometricIndices.pointGroup
attribute [local instance high] Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Endoscopy.TwistedSpace.quotientBorelSpace

private theorem rationalWeights : RationalWeights.{u,v} := by
  intro F _ _ _ _ _ M H J _ _ _ _ θ φ ψ hM N E δ R hR
  have hc (y : ↥R.reps) := (matchingClasses hM N E δ y.val (R.classes.mem y)).2 R
  refine ⟨fun y => (hc y).2.1, ?_⟩
  intro a m d S W _ _ L b D _ r v' hr hv hcoef weight stable
  have eq (y : ↥R.reps) : stable / (k y.val : ℝ) = weight y := by
    have hn : 0 < k y.val := (hc y).2.2.symm ▸ Finset.card_pos.mpr hR
    have ho : 0 < Nat.card D.val.Out := Nat.card_pos
    have hvol : fullVolume (d y) =
        (centralizerCount (m y) : ℝ) * (d y).quotient.ν.real Set.univ := by
      let := Fintype.ofFinite (IdentityComponent.RationalComponentQuotient (m y).Z)
      rw [centralizerCount_eq, Nat.card_eq_fintype_card]
      simp [fullVolume]
    dsimp only [stable, weight, x, iPrime]
    rw [hcoef y, hvol]
    exact distribute _ _ (Nat.cast_ne_zero.mpr ho.ne') (Nat.cast_ne_zero.mpr hr.ne')
      hv.ne' (Nat.cast_ne_zero.mpr (centralizerCount_pos (m y)).ne') (Nat.cast_ne_zero.mpr hn.ne')
  refine ⟨eq, ?_⟩
  have each (y : ↥R.reps) : weight y = stable / (R.reps.card : ℝ) := by
    rw [← eq, (hc y).2.2]
  simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  exact (mul_div_cancel₀ stable (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hR).ne')).symm

/-- The geometric row and the conversion of coefficients in X.3.2. -/
theorem geometricWeights : GeometricWeightsStatement.{u,v} :=
  ⟨matchingClasses, rationalWeights⟩

end Langlands.Stabilization.Local
