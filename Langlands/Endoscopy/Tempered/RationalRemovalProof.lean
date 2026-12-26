import Langlands.Endoscopy.Tempered.RationalRemovalStatement
import Langlands.Endoscopy.Tempered.ConnectedRemovalProof
import Langlands.Endoscopy.Tempered.GenericCopyProof
import Langlands.Endoscopy.Tempered.PinnedHeredityProof
import Langlands.Endoscopy.Tempered.InductionSplittingProof

/-! # From one fixed generic constituent to scalar comparison on rational points -/
noncomputable section
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.Tempered
open _root_.MeasureTheory HarmonicAnalysis Whittaker Induction Generic
open GenericIntertwining GenericIntertwining.RationalWeyl
open Plancherel.DynamicOppositeStandardIntertwining RationalHeredity
open Aubert.General.RationalPointFamily (SimpleRoot rootSet rootSet_subset)

universe g x j y h a w o p k l t u v s

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

private theorem generic_actions {G : Type g} [Group G] [TopologicalSpace G]
    {J : Type j} {X : J → Type x} [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]
    (R : ∀ b, Representation ℂ G (X b)) (T : ∀ b, (R b).IntertwiningMap (R b))
    (U : Subgroup G) (χ : U →* ℂˣ) (b₀ : J)
    {Y : Type y} [AddCommGroup Y] [Module ℂ Y] (π : Representation ℂ G Y)
    (emb : π.IntertwiningMap (R b₀)) (hπ : π.IsIrreducible)
    (hgen : Nontrivial (functionals U χ π)) (hne : emb ≠ 0)
    (hT : ∀ z, T b₀ (emb z) = emb z) (hdim : Module.finrank ℂ (functionals U χ (R b₀)) = 1)
    (unique : ∀ b, Nontrivial (functionals U χ (R b)) → b = b₀)
    (D : ∀ b, Splitting.{g,x,x,0} (R b)) : FixesGeneric T D U χ := by
  rintro ⟨b, i⟩ hi z
  change Nontrivial (functionals U χ ((D b).rep i)) at hi
  have hinc : (D b).inc i ≠ 0 := by
    have hn := CharacterSeparation.nontrivial_of_isIrreducible ((D b).irr i)
    obtain ⟨x, hx⟩ := exists_ne (0 : (D b).V i)
    intro he
    apply hx
    have hz : (D b).inc i x = 0 := congrArg (fun f => f x) he
    rw [← (D b).retract i x, hz, map_zero]
  have h := (genericCopy.{g,x,x,0,x,x} (R b) (D b) U χ ((D b).rep i) ((D b).inc i)
    ((D b).irr i) hi hinc).1
  have he := unique b h
  subst b
  have hex : ∃ w, emb w = (D b₀).inc i z :=
    (genericCopy.{g,x,x,0,y,x} (R b₀) (D b₀) U χ π emb hπ hgen hne).2 hdim
      ((D b₀).rep i) ((D b₀).inc i) ((D b₀).irr i) hi ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := hex
  change T b₀ ((D b₀).inc i z) = (D b₀).inc i z
  rw [← hw, hT]

/-- The occurrence used to impose the action need not be one of the summands
in the chosen trace calculation. -/
theorem removal_of_one_copy {G : Type g} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G] (dg : Measure G)
    [dg.IsHaarMeasure] (P : Parabolic G) (W : Lift P P)
    (U : Subgroup G) (χ : U →* ℂˣ) (N : Subgroup P.M) (ξ : N →* ℂˣ)
    (cells : InducedWhittaker.Cells P.P P.split.projection P.half U χ N ξ)
    {J : Type j} [Fintype J] (ρ : CharacterFamily.{g,j,v} P.M J)
    {S : Type s} (d : J → S → ℂ)
    (hs : ∀ b, IsSmooth ((ρ.rep b).comp P.split.projection))
    (hm : ∀ b, Nontrivial (functionals N ξ (ρ.rep b)) →
      Module.finrank ℂ (functionals N ξ (ρ.rep b)) = 1)
    (strong : SmoothStrong N ξ ρ.rep d) :
    let R := fixedInduction P.P P.split.projection P.half ρ W.levi.toMulEquiv
    (∀ b, IsAdmissible (R b)) → (∀ b, Nonempty (Splitting.{g,max g v,max g v,0} (R b))) →
    ∀ T : ∀ b, (R b).IntertwiningMap (R b), FixesOneCopy.{g,max g v,j,y} R T U χ →
      RemovalResult.{g,max g v,j,h,a,w,o,p,k,l,t} dg R T U χ := by
  intro R hR hsplit T hcopy
  obtain ⟨hP, hU, hC, hlim, hker, hgeom⟩ := cells
  have heredity (b : FixedClass ρ W.levi.toMulEquiv) :
      Nonempty (functionals N ξ (ρ.rep b.val) ≃ₗ[ℂ] functionals U χ (R b)) :=
    Whittaker.bruhatHeredity P.P U P.split.projection P.half χ N ξ (ρ.rep b.val)
      hP hU hC hlim hker hgeom (hs b.val)
  let D₀ := fun b => (hsplit b).some
  obtain ⟨b₀, Y, _, _, π, emb, hπ, hgen, hne, hT⟩ := hcopy
  have hb := (genericCopy.{g,max g v,max g v,0,y,max g v}
    (R b₀) (D₀ b₀) U χ π emb hπ hgen hne).1
  have hlevi := (heredity b₀).some.toEquiv.nontrivial_congr.mpr hb
  have hdim := (heredity b₀).some.finrank_eq.symm.trans (hm _ hlevi)
  have eq (b : J) (hgen' : Nontrivial (functionals N ξ (ρ.rep b))) : b = b₀.val := by
    obtain ⟨_, _, hu, _⟩ := strong
    exact (hu b hgen').trans (hu b₀.val hlevi).symm
  have hfix (b : J) (hgen' : Nontrivial (functionals N ξ (ρ.rep b))) :
      Nonempty (Representation.Equiv ((ρ.rep b).comp W.levi.toMulEquiv.symm.toMonoidHom)
        (ρ.rep b)) := by
    rw [eq b hgen']
    exact b₀.property
  have unique (b) (h : Nontrivial (functionals U χ (R b))) : b = b₀ :=
    Subtype.ext (eq b.val ((heredity b).some.toEquiv.nontrivial_congr.mpr h))
  have action := generic_actions R T U χ b₀ π emb hπ hgen hne hT hdim unique
  refine ⟨hR, ?_, hsplit, fun D => ⟨action D, ?_⟩⟩
  · obtain ⟨_, _, _, _, _, f, hf, _, hv⟩ := genericCoefficient dg U χ R hR T D₀ b₀ hdim
      (fun b hne h => hne (unique b h)) (action D₀)
    exact ⟨f, hf, hv⟩
  · intro H _ _ _ _ _ _ _ _ dh _ A _ σ M B _ U' χ' reg S' _ d' weight hw hs' e he
    have h := connectedRemoval dg P.P P.split.projection P.half U χ N ξ ρ d W.levi.toMulEquiv
      hP hU hC hlim hker hgeom hs hm strong hfix hR T D (action D) dh σ M U' χ' reg d' weight
      hw hs' e he
    exact ⟨h.1, h.2.1⟩

private theorem parabolic_eq {G : Type u} [Group G] [TopologicalSpace G] {P Q : Parabolic G}
    (hp : P.P = Q.P) (hm : P.M = Q.M) (hn : P.N = Q.N) : P = Q := by
  cases P
  cases Q
  simp only at hp hm hn
  subst_vars
  rfl

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

private theorem splitting_dominant (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i) (ν ζ : cocharacterLattice T) :
    haveI := hG.isAffineHom
    haveI := hG.smooth
    haveI := hi.isSplitSubtorus.mono
    let D := datum (CommGroupScheme.groupHom ζ ≫ i)
    IsGenericCocharacter i ν → Dominant i ν ζ →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ D.M V),
      IsAdmissible π → π.IsIrreducible → IsUnitarizable π →
      IsSmooth (π.comp D.split.projection) ∧ IsAdmissible (D.ind π) ∧
      Nonempty (Splitting.{u,max u v,max u v,0} (D.ind π)) := by
  have := hG.isAffineHom
  have := hG.smooth
  have := hi.isSplitSubtorus.mono
  have := (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).fintype
  intro D hν hζ
  let I := Finset.univ.filter fun α : SimpleRoot i ν => latticePairing T α.val ζ = 0
  have hI (α) : α ∈ rootSet i ν I ↔ α ∈ simpleRelativeRoots i ν ∧ latticePairing T α ζ = 0 := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.property, (Finset.mem_filter.mp ha).2⟩
    · rintro ⟨ha, hz⟩
      exact ⟨⟨α, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
  have hstd : IsStandardCocharacter i ν (rootSet i ν I) ζ := by
    refine ⟨rootSet_subset _ _ _, fun α ha => ((hI _).mp ha).2, ?_⟩
    intro α ha hn
    exact lt_of_le_of_ne (hζ α ha) (fun he => hn ((hI _).mpr ⟨ha, he.symm⟩))
  obtain ⟨hp, hm, hu⟩ := (standardCocharacter F G hG T i hi ν hν _ hstd.1).2 ζ hstd
  have he : standardInducingParabolic hG i hi ν hν I = D := by
    apply parabolic_eq
    · exact congrArg (fun P => P.carrier (Over.mk (𝟙 _))) hp
    · exact congrArg (fun M => M.carrier (Over.mk (𝟙 _))) hm
    · exact congrArg (fun N => N.carrier (Over.mk (𝟙 _))) hu
  rw [← he]
  intro V _ _ π
  exact (inductionSplitting.{u,v} F G hG T i hi ν hν I).2.2 π

/-- The rational-point comparison, with an intrinsic action hypothesis. -/
theorem rationalRemoval : RationalRemovalStatement.{j,y,h,a,w,o,p,k,l,t,u,v,s} := by
  intro F _ _ _ _ _ G hG T i hi ν ζ
  have := hG.isAffineHom
  have := hG.smooth
  have := hi.isSplitSubtorus.mono
  have := (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).fintype
  let : TotallyDisconnectedSpace (RationalPoint F G.X) :=
    rationalPoint_totallyDisconnectedSpace_of_localField F G.X
  intro D U hν hζ C ψ hc ha χ Uₘ χₘ _ _ dg _ J _ ρ Sₘ dₘ W hunit hm hs
  obtain ⟨w, hw, hw'⟩ := ha
  have cells := (pinnedHeredity F G hG T i hi ν ζ hν hζ C ψ hc).2.2 w hw hw'
  have split (b : J) := splitting_dominant F G hG T i hi ν ζ hν hζ (ρ.rep b)
    (ρ.adm b) (ρ.irr b) (hunit b)
  exact removal_of_one_copy dg D W U χ Uₘ χₘ cells ρ dₘ (fun b => (split b).1) hm hs
    (fun b => (split b.val).2.1) (fun b => (split b.val).2.2)

end Langlands.Endoscopy.Tempered
