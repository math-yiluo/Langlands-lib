import Langlands.Endoscopy.Weighted.ScalarParabolics
import Langlands.Endoscopy.Weighted.LocalVertices
import Langlands.GroupScheme.Rational.ParabolicAmbientTransport
import Langlands.Representation.Exponents.ArbitraryParabolicLeviReparametrization
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.Geometry.Building.KPZeroNormKernel

/-! # Iwasawa heights after extension of scalars -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Plancherel
open GroupScheme.GaloisPointComparison
open scoped ValuativeRel CategoryTheory.MonObj Pointwise

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    {G' M' : GroupScheme (Spec (CommRingCat.of K))} {i : M ⟶ G} {j : M' ⟶ G'}

local notation "bc" => GroupScheme.baseChange (baseMap F K)

/-- Identifications of an ambient group and a Levi over an extension field
with the scalar extensions of a pair over the ground field. -/
structure LeviExtension (i : M ⟶ G) (j : M' ⟶ G') where
  ambient : baseChanged F K G ≅ G'
  levi : baseChanged F K M ≅ M'
  square : (bc).map i ≫ ambient.hom = levi.hom ≫ j

namespace LeviExtension

variable (E : LeviExtension i j)

/-- Scalar extension of ambient rational points, in the specified coordinates. -/
def point : rationalPoints G →* rationalPoints G' :=
  (rationalPoints.map E.ambient.hom).comp (rationalExtend F K G)

/-- Scalar extension of rational characters of the Levi. -/
def character : rationalCharacters M →+ rationalCharacters M' :=
  (characterRestrict E.levi.inv).comp (rationalCharacters.baseChange (baseMap F K))

variable [ValuativeRel F] [ValuativeRel K] {B : IntegralModel ↥𝒪[F] F G}
    {B' : IntegralModel ↥𝒪[K] K G'}

/-- Indexing a complete list by actual parabolic images forgets no information. -/
def images (C : LocalParabolics B i) :
    Fin (C.n + 1) ≃ {P // IsRationalParabolicWithLevi i P} :=
  Equiv.ofBijective (fun a => ⟨SubgroupFunctor.range (C.chart a).p, (C.chart a).P,
    (C.chart a).p, (C.chart a).l, (C.chart a).parabolic, (C.chart a).levi,
    (C.chart a).inclusion, rfl⟩) (by
      refine ⟨fun _ _ h => C.distinct (congrArg Subtype.val h), ?_⟩
      rintro ⟨_, P, p, l, hp, hl, hi, rfl⟩
      obtain ⟨a, ha⟩ := C.complete P p l hp hl hi
      exact ⟨a, Subtype.ext ha⟩)

/-- Upper indices as parabolic images in the base-changed group. -/
def upperImages (D : LocalParabolics B' j) :
    Fin (D.n + 1) ≃ {P // IsRationalParabolicWithLevi ((bc).map i) P} :=
  Equiv.ofBijective (fun a => ⟨SubgroupFunctor.range ((D.chart a).p ≫ E.ambient.inv),
    (D.chart a).P, (D.chart a).p ≫ E.ambient.inv, E.levi.hom ≫ (D.chart a).l,
    (D.chart a).parabolic.comp_iso E.ambient.symm, (D.chart a).levi.iso_comp E.levi,
    by rw [← Category.assoc, Category.assoc E.levi.hom, (D.chart a).inclusion,
      ← E.square, Category.assoc, Iso.hom_inv_id, Category.comp_id], rfl⟩) (by
      constructor
      · intro a b h
        exact D.distinct ((SubgroupFunctor.range_comp_iso_eq_iff _ _ E.ambient.symm).mp
          (congrArg Subtype.val h))
      · rintro ⟨_, P, p, l, hp, hl, hi, rfl⟩
        obtain ⟨a, ha⟩ := D.complete P (p ≫ E.ambient.hom) (E.levi.inv ≫ l)
          (hp.comp_iso E.ambient) (hl.iso_comp E.levi.symm) (by
            rw [Category.assoc, ← Category.assoc l, hi, E.square, Iso.inv_hom_id_assoc])
        refine ⟨a, Subtype.ext ?_⟩
        have h := (SubgroupFunctor.range_comp_iso_eq_iff _ _ E.ambient.symm).mpr ha
        simpa only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] using h)

/-- Pair all charts by scalar extension of their subgroup images. -/
def chartEquiv (C : LocalParabolics B i) (D : LocalParabolics B' j)
    (hG : IsConnectedReductive G) (hG' : IsConnectedReductive G') (hM : IsConnectedReductive M)
    (hr : rationalCharacterRank M = rationalCharacterRank M') : Fin (C.n + 1) ≃ Fin (D.n + 1) :=
  (images C).trans ((ScalarParabolics.parabolicEquiv hG (IsConnectedReductive.of_iso E.ambient hG')
    hM (hr.trans (ScalarParabolics.rank_iso E.levi).symm) (by
      rw [← (C.chart 0).inclusion]
      exact (C.chart 0).levi.isClosedSubgroup.comp (C.chart 0).parabolic.isClosedSubgroup)).trans
        (E.upperImages D).symm)

/-- Matching is equality of parabolic images after pulling the upper inclusion back. -/
def Matches (C : LocalParabolic B i) (D : LocalParabolic B' j) : Prop :=
  SubgroupFunctor.range ((bc).map C.p) = SubgroupFunctor.range (D.p ≫ E.ambient.inv)

theorem matches_chartEquiv (C : LocalParabolics B i) (D : LocalParabolics B' j)
    (hG : IsConnectedReductive G) (hG' : IsConnectedReductive G') (hM : IsConnectedReductive M)
    (hr : rationalCharacterRank M = rationalCharacterRank M') (a : Fin (C.n + 1)) :
    E.Matches (C.chart a) (D.chart (E.chartEquiv C D hG hG' hM hr a)) := by
  unfold Matches
  rw [← SubgroupFunctor.range_baseChange]
  let P := ScalarParabolics.parabolicEquiv hG (IsConnectedReductive.of_iso E.ambient hG')
    hM (hr.trans (ScalarParabolics.rank_iso E.levi).symm) (i := i) (by
      rw [← (C.chart 0).inclusion]
      exact (C.chart 0).levi.isClosedSubgroup.comp (C.chart 0).parabolic.isClosedSubgroup)
  exact congrArg Subtype.val ((E.upperImages D).apply_symm_apply (P (images C a))).symm

variable {E} {C : LocalParabolic B i} {D : LocalParabolic B' j}

/-- Compare the two parabolic models in both directions, keeping track of
the inclusion of the Levi. -/
theorem Matches.factors (h : E.Matches C D) :
    ∃ (φ : baseChanged F K C.P ⟶ D.P) (ψ : D.P ⟶ baseChanged F K C.P),
      φ ≫ D.p = (bc).map C.p ≫ E.ambient.hom ∧
      D.l ≫ ψ = E.levi.inv ≫ (bc).map C.l ∧ φ ≫ ψ = 𝟙 _ := by
  have := (C.parabolic.isClosedSubgroup.baseChange (baseMap F K)).mono
  have : Mono (D.p ≫ E.ambient.inv).hom.hom.left :=
    (D.parabolic.comp_iso E.ambient.symm).isClosedSubgroup.mono
  have : Mono ((bc).map C.p).hom.hom := Over.mono_of_mono_left _
  have : Mono (D.p ≫ E.ambient.inv).hom.hom := Over.mono_of_mono_left _
  have hC : (SubgroupFunctor.range ((bc).map C.p)).IsRepresentedBy ((bc).map C.p) :=
    ⟨inferInstance, rfl⟩
  unfold Matches at h
  obtain ⟨φ, hφ⟩ := SubgroupFunctor.exists_factor_of_range_le h.le
  obtain ⟨ψ, hψ⟩ := SubgroupFunctor.exists_factor_of_range_le h.ge
  refine ⟨φ, ψ, ?_, ?_, ?_⟩
  · rw [← hφ, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · apply hC.hom_ext
    rw [Category.assoc, hψ, ← Category.assoc, D.inclusion, Category.assoc,
      ← Functor.map_comp, C.inclusion]
    have hs := congrArg (fun f => E.levi.inv ≫ f ≫ E.ambient.inv) E.square
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] using hs.symm
  · apply hC.hom_ext
    rw [Category.assoc, hψ, hφ, Category.id_comp]

/-- Retractions induce the same character once their restrictions to the
Levi agree. This uses triviality on the unipotent radical of the upper chart. -/
theorem retract_character (ψ : D.P ⟶ baseChanged F K C.P)
    (hl : D.l ≫ ψ = E.levi.inv ≫ (bc).map C.l) (χ : rationalCharacters M) :
    characterRestrict D.retract (E.character χ) =
      characterRestrict ψ (rationalCharacters.baseChange (baseMap F K)
        (characterRestrict C.retract χ)) := by
  rw [rationalCharacters.baseChange_characterRestrict]
  obtain ⟨U, r, _, hr, hmul, _, _⟩ := D.levi.exists_unipotentRadical_retraction
  let χ' := (rationalCharacters.baseChange (baseMap F K) χ).toMul
  change Additive.ofMul (D.retract ≫ E.levi.inv ≫ χ') =
    Additive.ofMul (ψ ≫ (bc).map C.retract ≫ χ')
  apply congrArg Additive.ofMul
  apply hom_eq_to_splitTorus_of_levi D.l r hr.1.isUnipotent hmul isSplitTorus_gm
  rw [← Category.assoc, D.retract_spec, Category.id_comp, ← Category.assoc, hl,
    Category.assoc, ← Category.assoc ((bc).map C.l), ← Functor.map_comp, C.retract_spec,
    (bc).map_id, Category.id_comp]

omit [ValuativeRel K] in
private theorem map_map {H₁ H₂ H₃ : GroupScheme (Spec (CommRingCat.of K))}
    (f : H₁ ⟶ H₂) (g : H₂ ⟶ H₃) (x : rationalPoints H₁) :
    rationalPoints.map g (rationalPoints.map f x) = rationalPoints.map (f ≫ g) x := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]

/-- Equality of valuation heights in an extension with unchanged orders. -/
theorem valuationHeight_extend (hOrd : ∀ x : F, FML.ord K (algebraMap F K x) = FML.ord F x)
    (x : rationalPoints M) (χ : rationalCharacters M) :
    valuationHeight (baseChanged F K M) (rationalExtend F K M x)
        (rationalCharacters.baseChange (baseMap F K) χ) = valuationHeight M x χ := by
  have he : (rationalCharacterValuation (baseChanged F K M) (rationalExtend F K M x)).toAdd
      (rationalCharacters.baseChange (baseMap F K) χ) =
      (rationalCharacterValuation M x).toAdd χ := by
    apply WithTop.coe_injective
    rw [← rationalCharacterValuation_ord, ← rationalCharacterValuation_ord,
      rationalCharacterEval_extend]
    exact hOrd (rationalCharacterEval χ x)
  simp only [valuationHeight, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply, he]

private theorem height_map (f : M ⟶ G) (x : rationalPoints M) (χ : rationalCharacters G) :
    valuationHeight G (rationalPoints.map f x) χ = valuationHeight M x (characterRestrict f χ) := by
  simp only [valuationHeight, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply,
    rationalCharacterValuation_characterRestrict]

variable [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom]

/-- The upper height evaluated on an extended character is the lower height.
Only forward preservation of the integral subgroup is needed. -/
theorem Matches.height (h : E.Matches C D)
    (hOrd : ∀ x : F, FML.ord K (algebraMap F K x) = FML.ord F x)
    (hint : ∀ x ∈ B.integralPoints, E.point x ∈ B'.integralPoints)
    (g : rationalPoints G) (χ : rationalCharacters M) :
    D.height (E.point g) (E.character χ) = C.height g χ := by
  obtain ⟨φ, ψ, hφ, hl, hψ⟩ := h.factors
  obtain ⟨_, ⟨x, rfl⟩, k, hk, hg⟩ := Set.eq_univ_iff_forall.mp C.covering g
  have hx : (rationalPoints.map C.p x)⁻¹ * g ∈ B.integralPoints := by
    rwa [← hg, inv_mul_cancel_left]
  let y := rationalExtend F K C.P x
  let z := rationalPoints.map φ y
  have hp : rationalPoints.map D.p z = E.point (rationalPoints.map C.p x) := by
    change rationalPoints.map D.p (rationalPoints.map φ y) =
      rationalPoints.map E.ambient.hom (rationalExtend F K G (rationalPoints.map C.p x))
    rw [map_map, hφ, rationalExtend_map, map_map]
  have hz : (rationalPoints.map D.p z)⁻¹ * E.point g ∈ B'.integralPoints := by
    rw [hp, ← map_inv, ← map_mul]
    exact hint _ hx
  have hzy : rationalPoints.map ψ z = y := by
    unfold z
    rw [map_map, hψ]
    simp [rationalPoints.map_apply]
  rw [D.height_eq _ z hz, C.height_eq _ x hx, height_map D.retract, height_map C.retract,
    retract_character ψ hl, ← height_map ψ, hzy]
  exact valuationHeight_extend hOrd x (characterRestrict C.retract χ)

end LeviExtension
end Langlands.Endoscopy.Weighted
