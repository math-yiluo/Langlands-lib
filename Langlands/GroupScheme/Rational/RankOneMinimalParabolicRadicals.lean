import Langlands.GroupScheme.Rational.ParabolicIntersectionSplitTorusProof
import Langlands.GroupScheme.Rational.SemistandardSpectralCoverageProof
import Langlands.GroupScheme.Rational.RootSignParabolicLie
import Langlands.GroupScheme.Dynamic.ConnectedProof
import Langlands.GroupScheme.Rational.AffineWeilParabolicRadicalTransportProof
import Langlands.GroupScheme.Dynamic.OppositeIntersection
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.StandardCocharacterFiniteness

/-!
# Unipotent radicals of two minimal parabolics in relative rank one

For a connected reductive group `G` over a field whose maximal split tori have one-dimensional
character lattice, the unipotent radicals of two distinct minimal parabolic subgroups meet
trivially, as subgroup functors of `G`.

The proof places both parabolics over one common maximal split torus `T`
(`parabolicIntersectionSplitTorus`) and presents them as dynamic parabolics `P(ν₁)`, `P(ν₂)` of
cocharacters `ν₁, ν₂` of `T` (`IsParabolicFunctor.exists_fixedTorusCocharacter`). Since every
character of `T` is an integer multiple of one generator `e`, the root-sign criterion
`RelativeRoot.parabolic_le_iff_nonnegative_rootSupport` compares the two parabolics through the
two integers `⟨e, ν₁⟩` and `⟨e, ν₂⟩`: if they do not have strictly opposite signs, one parabolic
contains the other, which minimality and distinctness exclude. Hence `P(ν₁) ≤ P(-ν₂)`, the
parabolic opposite to `P(ν₂)`. The unipotent radicals are the dynamic unipotent subgroups `U(ν₁)`,
`U(ν₂)`, and `U(ν₁) ⊓ U(ν₂) ≤ P(-ν₂) ⊓ U(ν₂)`, which is trivial by
`Dynamic.opposite_unipotent_inf_parabolic`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable {k : Type u} [Field k]

/-- If the character lattice of a split torus has rank one, then every character is an integer
multiple of one fixed character. -/
theorem IsSplitTorus.exists_forall_eq_zsmul_of_finrank_eq_one
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (hT : IsSplitTorus T.toGrp)
    (hrank : Module.finrank ℤ (characterLattice T) = 1) :
    ∃ e : characterLattice T, ∀ χ : characterLattice T, ∃ c : ℤ, χ = c • e := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  have := hI
  let eC : T ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  let eL : characterLattice T ≃+ (I → ℤ) :=
    (characterLattice.congr eC).trans (splitTorus.characterLatticeEquiv k I)
  have : Module.Free ℤ (characterLattice T) := Module.Free.of_equiv eL.toIntLinearEquiv.symm
  have : Module.Finite ℤ (characterLattice T) := Module.Finite.equiv eL.toIntLinearEquiv.symm
  let b := Module.finBasisOfFinrankEq ℤ (characterLattice T) hrank
  refine ⟨b 0, fun χ => ⟨b.repr χ 0, ?_⟩⟩
  have hsum := b.sum_repr χ
  rw [Fin.sum_univ_one] at hsum
  exact hsum.symm

/-- Two maximal split tori of a connected reductive group have character lattices of equal
rank. -/
theorem IsMaximalSplitTorus.finrank_characterLattice_eq
    {G : GroupScheme (Spec (CommRingCat.of k))} (hG : IsConnectedReductive G)
    {T T' : CommGroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G}
    (hi : IsMaximalSplitTorus i) (hi' : IsMaximalSplitTorus i') :
    Module.finrank ℤ (characterLattice T) = Module.finrank ℤ (characterLattice T') := by
  obtain ⟨-, e, -⟩ := (maximalSplitTorusConjugacy k G hG).1 T T' i i' hi hi'
  exact (characterLattice.congr (CommGroupScheme.isoOfGroupIso e)).toIntLinearEquiv.finrank_eq

/-- Every parabolic subgroup `j : P ⟶ G` of a connected reductive group has a unipotent radical.
Writing the image of `j` as a dynamic parabolic `P(χ)`, the dynamic unipotent subgroup `U(χ)`,
lifted into `P`, is one. -/
theorem IsParabolicSubgroup.exists_isUnipotentRadical
    {G P : GroupScheme (Spec (CommRingCat.of k))} (hG : IsConnectedReductive G)
    {j : P ⟶ G} (hj : IsParabolicSubgroup j) :
    ∃ (U : GroupScheme (Spec (CommRingCat.of k))) (r : U ⟶ P), IsUnipotentRadical r := by
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsClosedImmersion j.hom.hom.left := hj.isClosedSubgroup
  obtain ⟨χ, hχ⟩ := (parabolicDynamic k G hG P j hj.isClosedSubgroup).mp hj
  have hp : (Dynamic.parabolic χ).IsRepresentedBy j := ⟨Over.mono_of_mono_left _, hχ⟩
  have : IsAffineHom P.X.hom :=
    (Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_parabolic χ hp).isAffineHom
  have hle : SubgroupFunctor.range (Dynamic.Affine.unipotentHom χ) ≤ Dynamic.parabolic χ := by
    rw [(Dynamic.Affine.isRepresentedBy_unipotentHom χ).2]
    exact Dynamic.unipotent_le_parabolic χ
  have hrep₀ : (Dynamic.unipotent χ).IsRepresentedBy
      (hp.liftOfLE (Dynamic.Affine.unipotentHom χ) hle ≫ j) := by
    rw [hp.liftOfLE_comp]
    exact Dynamic.Affine.isRepresentedBy_unipotentHom χ
  exact ⟨_, _, (dynamicGeometricUnipotentRadical k G hG χ P _ j _ hp hrep₀).isUnipotentRadical⟩

/-- **Unipotent radicals of distinct minimal parabolics in relative rank one.** Let `G` be a
connected reductive group over a field `k` having a maximal split torus whose character lattice
has rank one. If `j₁ : P₁ ⟶ G` and `j₂ : P₂ ⟶ G` are minimal parabolic subgroups with different
images and `r₁ : U₁ ⟶ P₁`, `r₂ : U₂ ⟶ P₂` are their unipotent radicals, then the images of `U₁`
and `U₂` in `G` meet trivially. -/
theorem IsMinimalParabolicSubgroup.range_unipotentRadical_inf_eq_bot_of_finrank_eq_one
    {G : GroupScheme (Spec (CommRingCat.of k))} (hG : IsConnectedReductive G)
    {T₀ : CommGroupScheme (Spec (CommRingCat.of k))} {i₀ : T₀.toGrp ⟶ G}
    (hi₀ : IsMaximalSplitTorus i₀) (hrank : Module.finrank ℤ (characterLattice T₀) = 1)
    {P₁ P₂ U₁ U₂ : GroupScheme (Spec (CommRingCat.of k))} {j₁ : P₁ ⟶ G} {j₂ : P₂ ⟶ G}
    (hj₁ : IsMinimalParabolicSubgroup j₁) (hj₂ : IsMinimalParabolicSubgroup j₂)
    (hne : SubgroupFunctor.range j₁ ≠ SubgroupFunctor.range j₂)
    {r₁ : U₁ ⟶ P₁} {r₂ : U₂ ⟶ P₂} (hr₁ : IsUnipotentRadical r₁) (hr₂ : IsUnipotentRadical r₂) :
    SubgroupFunctor.range (r₁ ≫ j₁) ⊓ SubgroupFunctor.range (r₂ ≫ j₂) = ⊥ := by
  let := hG.isAffineHom
  let := hG.smooth
  let := hG.connectedSpace
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨T, i, hi, f₁, f₂, hf₁, hf₂⟩ :=
    parabolicIntersectionSplitTorus k G hG P₁ P₂ j₁ j₂ hj₁.1 hj₂.1
  obtain ⟨ν₁, hν₁⟩ := IsParabolicFunctor.exists_fixedTorusCocharacter hG hi
    ⟨P₁, j₁, hj₁.1, rfl⟩ (SubgroupFunctor.range_le_of_factor f₁ hf₁)
  obtain ⟨ν₂, hν₂⟩ := IsParabolicFunctor.exists_fixedTorusCocharacter hG hi
    ⟨P₂, j₂, hj₂.1, rfl⟩ (SubgroupFunctor.range_le_of_factor f₂ hf₂)
  have hrankT : Module.finrank ℤ (characterLattice T) = 1 :=
    (IsMaximalSplitTorus.finrank_characterLattice_eq hG hi hi₀).trans hrank
  obtain ⟨e, he⟩ := hi.1.1.exists_forall_eq_zsmul_of_finrank_eq_one hrankT
  have hpair : ∀ (c : ℤ) (ν : cocharacterLattice T),
      latticePairing T (c • e) ν = c * latticePairing T e ν := by
    intro c ν
    simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  have hcrit := RelativeRoot.parabolic_le_iff_nonnegative_rootSupport dynamicConnected hi.1.1 i
  -- The parabolic `P(ν₁)` lies in the parabolic opposite to `P(ν₂)`.
  have hkey : Dynamic.parabolic (CommGroupScheme.groupHom ν₁ ≫ i) ≤
      Dynamic.parabolic (CommGroupScheme.groupHom (-ν₂) ≫ i) := by
    by_cases hs₁ : latticePairing T e ν₁ = 0
    · exfalso
      apply hne
      symm
      apply hj₁.2 P₂ j₂ hj₂.1
      rw [← hν₁, ← hν₂]
      refine (hcrit ν₂ ν₁).mpr fun χ _ _ => ?_
      obtain ⟨c, rfl⟩ := he χ
      rw [hpair, hs₁, mul_zero]
    by_cases hs : 0 ≤ latticePairing T e ν₁ * latticePairing T e ν₂
    · exfalso
      apply hne
      apply hj₂.2 P₁ j₁ hj₁.1
      rw [← hν₁, ← hν₂]
      refine (hcrit ν₁ ν₂).mpr fun χ _ hχ => ?_
      obtain ⟨c, rfl⟩ := he χ
      rw [hpair] at hχ ⊢
      have hsq : 0 < latticePairing T e ν₁ ^ 2 := by positivity
      nlinarith [mul_nonneg hχ hs]
    · refine (hcrit ν₁ (-ν₂)).mpr fun χ _ hχ => ?_
      obtain ⟨c, rfl⟩ := he χ
      rw [hpair] at hχ ⊢
      rw [map_neg, mul_neg, neg_nonneg]
      have hsq : 0 < latticePairing T e ν₁ ^ 2 := by positivity
      have hs' := (not_le.mp hs).le
      nlinarith [mul_nonneg hχ (neg_nonneg.mpr hs')]
  -- The unipotent radicals are the dynamic unipotent subgroups.
  have : IsClosedImmersion j₁.hom.hom.left := hj₁.1.isClosedSubgroup
  have : IsClosedImmersion j₂.hom.hom.left := hj₂.1.isClosedSubgroup
  have hrep₁ : (Dynamic.parabolic (CommGroupScheme.groupHom ν₁ ≫ i)).IsRepresentedBy j₁ :=
    ⟨Over.mono_of_mono_left _, hν₁.symm⟩
  have hrep₂ : (Dynamic.parabolic (CommGroupScheme.groupHom ν₂ ≫ i)).IsRepresentedBy j₂ :=
    ⟨Over.mono_of_mono_left _, hν₂.symm⟩
  rw [(AffineWeilParabolicRadicalTransport.isRepresentedBy_unipotent_of_isUnipotentRadical
      hG _ hrep₁ hr₁).2,
    (AffineWeilParabolicRadicalTransport.isRepresentedBy_unipotent_of_isUnipotentRadical
      hG _ hrep₂ hr₂).2]
  have hopp := groupHom_neg_comp_eq_oppositeCocharacter i (-ν₂)
  rw [neg_neg] at hopp
  rw [hopp]
  have hbot := Dynamic.opposite_unipotent_inf_parabolic (CommGroupScheme.groupHom (-ν₂) ≫ i)
  ext S' : 1
  rw [SubgroupFunctor.inf_carrier, SubgroupFunctor.bot_carrier, eq_bot_iff]
  intro x hx
  rw [← SubgroupFunctor.bot_carrier (G := G) S', ← hbot, SubgroupFunctor.inf_carrier]
  exact Subgroup.mem_inf.mpr ⟨(Subgroup.mem_inf.mp hx).2,
    SubgroupFunctor.le_def.mp hkey S'
      (SubgroupFunctor.le_def.mp (Dynamic.unipotent_le_parabolic _) S'
        (Subgroup.mem_inf.mp hx).1)⟩

end Langlands.GroupScheme
