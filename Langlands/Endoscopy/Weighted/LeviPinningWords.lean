import Langlands.Endoscopy.Weighted.LeviPreimageDerived
import Langlands.Endoscopy.Weighted.PinningCoverRestriction
import Langlands.Endoscopy.Weighted.LieRankOneWords
import Langlands.GroupScheme.Rational.TorusCentralizerImage

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Principal TwistedConjugacy GeometricIntegralForms GaloisPointComparison
open TorusAbelianization LeviCoverIndexProof
open scoped _root_.CategoryTheory.MonObj MatrixGroups
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

namespace PinnedTorus
variable {Γ U V J H Y : Type*} [Group Γ] [CommGroup U] [CommGroup V]
  [Group J] [Group H] [MulDistribMulAction Γ J] [MulAction Γ Y]
  {B : TwistedSpace H Y} {π : J →* H} {C : TorusComplex Γ U V}
  {T : PinnedTorus C B π} {K I : Type*} [Field K]

/-- Rank one homomorphisms in the coordinates of the chosen torus. -/
structure RankOneWords (T : PinnedTorus C B π) (K I : Type*) [Field K] where
  φ : I → SL(2,K) →* J
  v : Γ → List (I × Kˣ)
  w : Γ → List I
  coroot : ∀ σ, T.sc (T.r σ) = ((v σ).map fun a => φ a.1 (FoldedLift.diagonal a.2)).prod
  word : ∀ σ, T.n σ = ((w σ).map fun i => φ i (FoldedLift.reflection K)).prod

namespace RankOneWords
variable [CharZero K] (W : T.RankOneWords K I)
include W

theorem coroot_mem (σ : Γ) : T.sc (T.r σ) ∈ commutator J := by
  rw [W.coroot]
  apply Subgroup.list_prod_mem
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact LieSplitting.RankOneWords.image _ _

theorem word_mem (σ : Γ) : T.n σ ∈ commutator J := by
  rw [W.word]
  apply Subgroup.list_prod_mem
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact LieSplitting.RankOneWords.image _ _

variable {U₀ J₀ : Type*} [CommGroup U₀] [Group J₀] [MulDistribMulAction Γ J₀]
  {π₀ : J₀ →* H} {C₀ : TorusComplex Γ U₀ V} {f : C₀.Map C}
  (D : T.CoverRestriction f π₀) (h : commutator J ≤ D.φ.range)

def lift (h : commutator J ≤ D.φ.range) (i : I) : SL(2,K) →* J₀ :=
  (MonoidHom.ofInjective D.inj).symm.toMonoidHom.comp
    ((W.φ i).codRestrict D.φ.range (fun _ => h (LieSplitting.RankOneWords.image _ _)))

theorem lift_apply (i : I) (x : SL(2,K)) : D.φ (W.lift D h i x) = W.φ i x := by
  let y : D.φ.range := ⟨W.φ i x,h (LieSplitting.RankOneWords.image _ _)⟩
  exact congrArg Subtype.val ((MonoidHom.ofInjective D.inj).apply_symm_apply y)

def restricted (h : commutator J ≤ D.φ.range) : D.smaller.RankOneWords K I where
  φ := W.lift D h
  v := W.v
  w := W.w
  coroot σ := by
    apply D.inj
    change D.φ (D.sc (D.r σ)) = _
    rw [← D.torus,D.map_r,W.coroot,map_list_prod,List.map_map]
    simp only [Function.comp_def,W.lift_apply]
  word σ := by
    apply D.inj
    change D.φ (D.n σ) = _
    rw [D.map_n,W.word,map_list_prod,List.map_map]
    simp only [Function.comp_def,W.lift_apply]

end RankOneWords
end PinnedTorus

namespace LeviPinningSquare
variable {F : Type} [Field F] {M G : GroupScheme (Spec (CommRingCat.of F))}
  {a : AlgebraicFundamentalGroup.Choice F M} {b : AlgebraicFundamentalGroup.Choice F G}
  {f : M ⟶ G} (R : LeviPinningSquare a b f)
  {j : b.torus.toGrp ⟶ M} (hj : j ≫ f = b.inclusion)
  (ha : a.inclusion = CommGroupScheme.groupHom R.i.hom ≫ j)
  {A : CommGroupScheme (Spec (CommRingCat.of F))} {z : A.toGrp ⟶ G}

/-- The split component may map to the ambient group with a kernel. -/
theorem derived_of_split (a : AlgebraicFundamentalGroup.Choice F M)
    (b : AlgebraicFundamentalGroup.Choice F G) (hz : IsSplitTorus A.toGrp)
    (hf : (torusCentralizer z).IsRepresentedBy f) (hcl : IsClosedSubgroup f) :
    IsDerivedSubgroup (intoPreimage a b f) := by
  have := b.isCover.isConnectedReductive.isAffineHom
  let d := hz.dominantFactorization z
  exact derived a b d.isSplitSubtorus (by rw [d.torusCentralizer_eq hz]; exact hf) hcl

variable {K : Type} [Field K] [Algebra F K] [CharZero K]
  {V : CommGroupScheme (Spec (CommRingCat.of F))} {d : b.torus ⟶ V}
  {H Y : Type} [Group H] [MulAction (K ≃ₐ[F] K) Y] {B : TwistedSpace H Y}
  (ρ : GeometricLie.Points K M →* H)
  (T : PinnedTorus (points K (b.scToTorus ≫ d)) B (preimageProjection b f ρ))
  (hs : T.sc = affinePointsTarget _ (torusInPreimage hj) (CommAlgCat.of F K))
  {I : Type}

local notation "Ω" => CommAlgCat.of F K
local notation "φ₀" => affinePointsTarget _ (intoPreimage a b f) Ω

omit [CharZero K] in
include ha hs in
theorem torus_points (x : Points F K a.scTorus) :
    T.sc ((R.geometric K d).f₀ x) = φ₀ ((ambient K a).sc x) := by
  rw [hs]
  change (x ≫ (CommGroupScheme.groupHom R.torus).hom.hom) ≫ (torusInPreimage hj).hom.hom =
    (x ≫ a.scInclusion.hom.hom) ≫ (intoPreimage a b f).hom.hom
  rw [Category.assoc,Category.assoc,← Grp.comp_hom_hom,R.torus_commutes hj ha,Grp.comp_hom_hom]

/-- Recover all covering torus coordinates of a Levi pinning from rank
one words and a conjugator chosen in the image of the Levi cover. -/
def restriction (hz : IsSplitTorus A.toGrp) (hf : (torusCentralizer z).IsRepresentedBy f)
    (hcl : IsClosedSubgroup f) (ha : a.inclusion = CommGroupScheme.groupHom R.i.hom ≫ j)
    (hs : T.sc = affinePointsTarget _ (torusInPreimage hj) Ω) (hg : T.g ∈ (φ₀).range)
    (W : T.RankOneWords K I) :
    T.CoverRestriction (R.geometric K d) (ρ.comp (projection K a)) := by
  have hd := derived_of_split a b hz hf hcl
  have : Mono (intoPreimage a b f).hom.hom := hd.isRepresentedBy.1
  have hi : Function.Injective φ₀ := Rigid.QuotientMap.affinePointsTarget_injective _
  have hm : commutator _ ≤ (φ₀).range := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [commutatorElement_def]
    exact hd.containsCommutators _ x y
  have ht := R.torus_points hj ha ρ T hs
  refine {
    same := R.geometric_same K d
    φ := φ₀
    inj := hi
    equiv := fun σ g => (conjugate_comp (intoPreimage a b f) σ g).symm
    projection := ?_
    sc := (ambient K a).sc
    sc_injective := (ambient K a).injective
    torus := ht
    preimage := ?_
    conjugator := hg
    coroot := fun σ => hm (W.coroot_mem σ)
    word := fun σ => hm (W.word_mem σ)
    regular := ?_ }
  · intro g
    apply congrArg ρ
    change (g ≫ (intoPreimage a b f).hom.hom) ≫ (subgroupIntersectionSnd _ _).hom.hom =
      g ≫ (a.covering ≫ a.derivedInclusion).hom.hom
    rw [Category.assoc,← Grp.comp_hom_hom,intoPreimage_snd]
  · intro g u e
    rw [hs] at e
    exact R.torus_preimage hj ha g u e
  · intro w hw
    apply IsLocallyConstant.desc w (R.geometric K d).f₀ hw
    intro x y e
    apply (ambient K a).injective
    apply hi
    rw [← ht,← ht,e]

end LeviPinningSquare
end Langlands.Endoscopy.Weighted
