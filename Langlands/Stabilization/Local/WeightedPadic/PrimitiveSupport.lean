import Langlands.Stabilization.Local.WeightedPadic.PrimitivePhase
import Langlands.Representation.Exponents.LeviCuspidalEmbeddingSteps
import Langlands.Representation.Exponents.MaximalLeviTwistReduction
import Langlands.Representation.Exponents.LeviInductionFiniteLengthProof
import Langlands.Representation.Exponents.TemperedIrreducibleDiscreteSeriesStatement

/-! # Counting twists within an orbit of inducing data -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.Generation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Plancherel
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F}
  {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Support

scoped instance affine {G : GroupScheme (Spec (CommRingCat.of F))} (P : ParabolicDatum G) :
    IsAffineHom P.M.X.hom := P.hl.isConnectedReductive.isAffineHom

scoped instance affineLeft {G : GroupScheme (Spec (CommRingCat.of F))} (P : ParabolicDatum G) :
    IsAffine P.M.X.left := isAffine_of_isAffineHom P.M.X.hom

scoped instance finiteType {G : GroupScheme (Spec (CommRingCat.of F))} (P : ParabolicDatum G) :
    LocallyOfFiniteType P.M.X.hom := by have := P.hl.isConnectedReductive.smooth; infer_instance

scoped instance nonarch (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] : NonarchimedeanGroup (rationalPoints G) :=
  rationalPoints_nonarchimedeanGroup G

/-- A discrete series on actual points, with all Haar measures allowed on the central quotient. -/
def Discrete {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (σ : SmoothRep.{0,0,u} ℂ H) : Prop :=
  σ.IsIrreducible ∧ ∀ [MeasurableSpace (H ⧸ Subgroup.center H)] [BorelSpace (H ⧸ Subgroup.center H)]
    (dg : Measure (H ⧸ Subgroup.center H)) [dg.IsHaarMeasure],
      IsSquareIntegrableModCenter σ.representation dg

abbrev Parameters (G : GroupScheme (Spec (CommRingCat.of F))) [TopologicalSpace (rationalPoints G)] :=
  unitaryUnramifiedCharacters (fun χ => (rationalNormCharacters G χ).toMul)

abbrev pair (X : SourceSpace F) (P : ParabolicDatum X.G) : MW.ParabolicPair X.G :=
  ⟨X.D.reductive,P.P,P.M,P.p,P.l,P.hp,P.hl⟩

abbrev induction (X : SourceSpace F) (P : ParabolicDatum X.G) :=
  leviInductionFunctor.{0,u} P.p P.l P.r P.hp P.hr P.hl P.hmul

/-- The ordinary and twisted automorphisms preserving the inducing datum with
its respective character correction. -/
def symmetries (X : SourceSpace F) (P : ParabolicDatum X.G)
    (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)) : Set (P.M ≅ P.M) :=
  {β | ∃ (g : rationalPoints X.G) (T : σ ≃ₗ[ℂ] σ),
    (β.hom ≫ P.l ≫ P.p = (P.l ≫ P.p) ≫ (X.G.innerIso g).hom ∧
      ∀ m v, σ.representation (rationalPoints.map β.hom m) (T v) = T (σ.representation m v)) ∨
    (β.hom ≫ P.l ≫ P.p = (P.l ≫ P.p) ≫ (adjointAt X.α g).hom ∧
      ∀ m v, σ.representation (rationalPoints.map β.hom m) (T v) =
        (X.D.ω (rationalPoints.map (P.l ≫ P.p) m) : ℂ) • T (σ.representation m v))}

/-- There is a twisted transport in the set, and every fixed central
cocharacter already has central image in the ambient group. -/
def Rigid (X : SourceSpace F) (P : ParabolicDatum X.G)
    (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)) : Prop :=
  (∃ β ∈ symmetries X P σ, ∃ g : rationalPoints X.G,
    β.hom ≫ P.l ≫ P.p = (P.l ≫ P.p) ≫ (adjointAt X.α g).hom) ∧
  ∀ ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ P.M, IsCentral ν →
    (∀ β ∈ symmetries X P σ, ν ≫ β.hom = ν) → IsCentral (ν ≫ P.l ≫ P.p)

/-- An injective intertwiner into normalized induction. -/
def Occurs (τ : TemperedOmega.{u} X) (P : ParabolicDatum X.G)
    (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)) : Prop :=
  ∃ f : τ.π.representation.IntertwiningMap ((induction X P).obj σ).representation, Function.Injective f

variable (X : SourceSpace F) (P : ParabolicDatum X.G) (d : Weighted.HeightImage X.α ≃+ Λ)

private def ambientUnramified (t : RealTorus Λ) :
    unramifiedCharacters (fun χ => (rationalNormCharacters X.G χ).toMul) := by
  let D := heightCoordinates (Weighted.twistedHeight X.α) d 0
  have hc : Continuous (ambientCharacter X d t) :=
    (D.loc.comp (fun x => Units.mk0 (phase x t) (Complex.exp_ne_zero _))).continuous
  refine ⟨⟨ambientCharacter X d t,hc⟩,?_⟩
  intro g hg
  have hv := (mem_rationalCommonNormKernel_iff_valuation X.G g).mp hg
  have h : (Weighted.twistedLog X.α).rangeRestrict (Additive.ofMul g) = 0 := by
    apply Subtype.ext
    funext χ
    change (localHeight X.G g).toAdd χ.val = 0
    rw [localHeight_apply, rationalNormLogarithm_eq_intValuation, hv]
    simp
  change ambientCharacter X d t g = 1
  apply Units.ext
  change phase (d ((Weighted.twistedLog X.α).rangeRestrict (Additive.ofMul g))) t = 1
  simp [h,phase]

private theorem move_twist (hΛ : FullLattice Λ) (τ : TemperedOmega.{u} X)
    (σ δ ε : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)) (h : Occurs τ P δ)
    (ξ ζ : Parameters P.M) (e : δ.representation.Equiv (twist ξ.val.toMonoidHom σ.representation))
    (f : ε.representation.Equiv (twist ζ.val.toMonoidHom σ.representation))
    (he : ξ.val.toMonoidHom.comp (supportHeight (pair X P) X.α).ker.subtype =
          ζ.val.toMonoidHom.comp (supportHeight (pair X P) X.α).ker.subtype) :
    ∃ t, ((τ.imaginaryTwist d t).π).IsSubquotient ((induction X P).obj ε) := by
  obtain ⟨t,ht⟩ := exists_ambientCharacter X d hΛ (pair X P) ξ.val.toMonoidHom ζ.val.toMonoidHom
    ξ.property.2 ζ.property.2 he
  let χ := ambientUnramified X d t
  let χ' := leviRestrictedCharacter P.p P.l χ.val.toMonoidHom
  have hχ : χ' * ξ.val.toMonoidHom = ζ.val.toMonoidHom := MonoidHom.ext ht
  have ht' : twist χ' (twist ξ.val.toMonoidHom σ.representation) =
      twist ζ.val.toMonoidHom σ.representation := by rw [twist_twist, hχ]
  let E := ((twistEquiv χ' e).trans (equivOfRepresentationEq ht')).trans f.symm
  let R := δ.twist χ' (isOpen_ker_leviRestrictedCharacter P.p P.l P.hp P.hl χ.val)
  let a : R ≅ ε := SmoothRep.mkIso E
  let b := leviInductionUnramifiedTwistIso P.p P.l P.r P.hp P.hr P.hl P.hmul χ δ
  let q := SmoothRep.equivOfIso (b.symm ≪≫ (induction X P).mapIso a)
  obtain ⟨j,hj⟩ := h
  let i : (τ.imaginaryTwist d t).π.representation.IntertwiningMap
      ((induction X P).obj ε).representation :=
    q.toIntertwiningMap.comp (twistIntertwining χ.val.toMonoidHom j)
  refine ⟨t, SmoothRep.isSubquotient_iff_exists.mpr
    ⟨(τ.imaginaryTwist d t).π, SmoothRep.ofHom i, 𝟙 _, ?_, ?_⟩⟩
  · exact q.injective.comp hj
  · exact Function.surjective_id

/-- Count the range of a map by counting it separately on each fiber of a
second map with finite range. -/
theorem finite_by_fibers {I J K : Type*} (f : I → J) (g : I → K) (hf : (Set.range f).Finite)
    (h : ∀ i, (Set.range fun j : {j // f j = f i} => g j.val).Finite) : (Set.range g).Finite := by
  choose r hr using fun j : Set.range f => j.property
  let := hf.fintype
  apply (Set.finite_iUnion (fun j => h (r j))).subset
  rintro _ ⟨i,rfl⟩
  exact Set.mem_iUnion.mpr ⟨⟨f i,i,rfl⟩,⟨i,(hr ⟨f i,i,rfl⟩).symm⟩,rfl⟩

private theorem parameter_eq (ξ : Parameters P.M) (x y : rationalPoints P.M)
    (h : rationalCharacterValuation P.M x = rationalCharacterValuation P.M y) :
    ξ.val.toMonoidHom x = ξ.val.toMonoidHom y := by
  have he : x / y ∈ rationalCommonNormKernel P.M := by
    rw [← rationalCharacterValuation_ker, MonoidHom.mem_ker, map_div, div_eq_one, h]
  exact div_eq_one.mp (by rw [← map_div]; exact ξ.property.1 he)

private theorem equation {σ δ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)}
    (hi : δ.IsIrreducible) (c : UnitaryCentralCharacter σ.representation)
    (ξ : Parameters P.M) (e : δ.representation.Equiv (twist ξ.val.toMonoidHom σ.representation))
    (β : P.M ≅ P.M) (h : β ∈ symmetries X P δ)
    (m : rationalPoints P.M) (hm : m ∈ Subgroup.center (rationalPoints P.M)) :
    let C (x : rationalPoints P.M) := if hx : x ∈ Subgroup.center _ then c.character ⟨x,hx⟩ else 1
    let y := rationalPoints.map β.hom m
    C y * ξ.val.toMonoidHom y = C m * ξ.val.toMonoidHom m ∨
      C y * ξ.val.toMonoidHom y = X.D.ω (rationalPoints.map (P.l ≫ P.p) m) *
        (C m * ξ.val.toMonoidHom m) := by
  let y := rationalPoints.map β.hom m
  have hy : y ∈ Subgroup.center (rationalPoints P.M) := by
    rw [Subgroup.mem_center_iff]
    intro x
    obtain ⟨a,rfl⟩ := (rationalPoints.mapEquiv β).surjective x
    exact ((map_mul (rationalPoints.map β.hom) a m).symm.trans
      (congrArg (rationalPoints.map β.hom) (Subgroup.mem_center_iff.mp hm a))).trans (map_mul _ _ _)
  let C (x : rationalPoints P.M) := if hx : x ∈ Subgroup.center _ then c.character ⟨x,hx⟩ else 1
  have hC (x : rationalPoints P.M) (hx : x ∈ Subgroup.center _) (v : δ) :
      δ.representation x v = ((C x * ξ.val.toMonoidHom x : ℂˣ) : ℂ) • v := by
    apply e.toLinearEquiv.injective
    rw [map_smul]
    refine (e.toIntertwiningMap.isIntertwining _ _ x v).trans ?_
    change (ξ.val.toMonoidHom x : ℂ) • σ.representation x (e v) = _
    have hc := c.acts ⟨x,hx⟩ (e v)
    change σ.representation x (e v) = _ at hc
    rw [hc, ← mul_smul, Units.val_mul, mul_comm]
    simp [C, hx]
  obtain ⟨g,T,hT⟩ := h
  have : Nontrivial δ := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (rationalPoints P.M))
    δ.representation.asModule
  obtain ⟨v,hv⟩ := exists_ne (0 : δ)
  have hn := (map_ne_zero_iff T T.injective).mpr hv
  rcases hT with ⟨_,hT⟩ | ⟨_,hT⟩
  · left
    have hh := hT m v
    rw [hC _ hy, hC _ hm, map_smul] at hh
    exact Units.ext (smul_left_injective ℂ hn hh)
  · right
    have hh := hT m v
    rw [hC _ hy, hC _ hm, map_smul, ← mul_smul] at hh
    exact Units.ext (smul_left_injective ℂ hn hh)

/-- Within one unitary unramified orbit, rigidity of the inducing data suffices
for finiteness of the twist classes of irreducible pairs embedded in the inductions. -/
theorem finite_orbit (hΛ : FullLattice Λ) {I : Type*} (τ : I → TemperedOmega.{u} X)
    (hi : ∀ i, (τ i).π.IsIrreducible) (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M))
    (hσ : Discrete σ) (δ : I → SmoothRep.{0,0,u} ℂ (rationalPoints P.M))
    (hd : ∀ i, (δ i).IsIrreducible) (ho : ∀ i, Occurs (τ i) P (δ i))
    (hr : ∀ i, Rigid X P (δ i))
    (he : ∀ i, ∃ ξ : Parameters P.M,
      Nonempty ((δ i).representation.Equiv (twist ξ.val.toMonoidHom σ.representation))) :
    (Set.range fun i => twistClass d (τ i)).Finite := by
  let : MeasurableSpace (rationalPoints P.M ⧸ Subgroup.center _) := borel _
  let : BorelSpace (rationalPoints P.M ⧸ Subgroup.center _) := ⟨rfl⟩
  obtain ⟨c,_⟩ := (hσ.2 Measure.haar).2
  let C (x : rationalPoints P.M) := if hx : x ∈ Subgroup.center _ then c.character ⟨x,hx⟩ else 1
  choose ξ e using he
  let U := (supportHeight (pair X P) X.α).ker
  have hk : (Set.range fun i => (ξ i).val.toMonoidHom.comp U.subtype).Finite := by
    refine finite_kernel_restrictions (pair X P) X.D.finiteOrder (fun i => (ξ i).val.toMonoidHom)
      (fun i => parameter_eq X P (ξ i)) C (fun m => X.D.ω (rationalPoints.map (P.l ≫ P.p) m))
      (fun i => symmetries X P (δ i)) ?_ (fun i => (hr i).1)
      (fun i => equation X P (hd i) c (ξ i) (e i).some) (fun i => (hr i).2)
    rintro i β ⟨g,T,⟨h,_⟩ | ⟨h,_⟩⟩
    · exact ⟨g,Or.inl h⟩
    · exact ⟨g,Or.inr h⟩
  refine finite_by_fibers _ _ hk (fun i => ?_)
  have hR : ((induction X P).obj (δ i)).HasFiniteLength :=
    leviInductionFiniteLength F X.G X.D.reductive P.P P.M P.U P.p P.l P.r P.hp P.hl P.hr
      P.hmul (δ i) (SmoothRep.hasFiniteLength_of_isIrreducible (hd i))
  exact finite_twistClass d (I := {j // (ξ j).val.toMonoidHom.comp U.subtype =
    (ξ i).val.toMonoidHom.comp U.subtype}) (fun j => τ j.val) (fun j => hi j.val) _ hR
    (fun j => move_twist X P d hΛ (τ j.val) σ (δ j.val) (δ i) (ho j.val) (ξ j.val) (ξ i)
      (e j.val).some (e i).some j.property)

end Support
end Langlands.Stabilization.Local.WeightedPadic.Generation
