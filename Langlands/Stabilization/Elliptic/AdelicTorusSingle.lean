import Langlands.Stabilization.Elliptic.AdelicTorusArithmetic

/-! Single-place transfer of the norm-zero formula for a torus. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped Classical Topology

namespace Langlands.Stabilization.Elliptic.TorusTransfer

open Global Global.AdelicFunctoriality Global.CompletionPadic GroupScheme Galois GaloisCohomology
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global ClassFieldTheory.Local
open scoped Global.AdelicFunctoriality.FiniteExtension

attribute [local instance] relativeIdeleAction relativeIdeleClassAction
  isGalois_adicCompletion FiniteExtension.local_finite

variable {F : Type} [Field F] [NumberField F]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (ι : PlaceEmbeddings F (AlgebraicClosure F))
  (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E]

local notation "ρ" => cocharacterLattice.galoisRepresentation F E T

/-- The relation of an adelic cocycle to a chosen cocharacter in the global pairing. -/
def GivesValue (x : lattice F T E) (b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp)
    (hb : IsAdelicCocycle F T b) : Prop :=
  ∀ κ : fixedDual (geometricAction F T),
    HasAdelicTorusValue F T (reduction F T b hb) κ
      (κ.val (Multiplicative.ofAdd (cocharacterLattice.towerExtension F E
        (AlgebraicClosure F) T x)))

variable [FiniteDimensional F E]

private theorem witness {H : Type} [Group H] [Fintype H] {d : H →* Gal(E/F)}
    (R : Representatives d) [Fintype (Gal(E/F) ⧸ d.range)] (x : lattice F T E)
    (z : H × H → Ideles E)
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
    (hx : (∑ h : H, ρ (d h) x) = 0) (hz : CompatibleLift d z) :
    ∃ hb : IsAdelicCocycle F T (adelicLift F T E R x z),
      GivesValue T E x (adelicLift F T E R x z) hb := by
  have hπ : IsLocallyConstant (AlgEquiv.restrictNormalHom E :
      Gal(AlgebraicClosure F/F) →* Gal(E/F)) :=
    (IsLocallyConstant.of_discrete (id : Gal(E/F) → Gal(E/F))).comp_continuous
      (InfiniteGalois.restrictNormalHom_continuous E)
  obtain ⟨hc, y, hy, a, ha, he⟩ := hz
  have hb := adelicLift_cocycle F T E R x z hs hπ hx hc
  exact ⟨hb, adelicLift_value F T E R x z hs hx y hy a ha he hb⟩

section Finite

variable (v : HeightOneSpectrum (𝓞 F))
local notation "q" => localPlace ι E v
local notation "L" => v.adicCompletion F
local notation "D" => FundamentalClass.decompositionHom v q

/-- The finite norm-zero formula expressed using the global cocharacter lattice
and the embedding into the local algebraic closure. -/
def finiteFormula (x : lattice F T E) (z : CompletionUnitCocycle v q)
    (s : Gal(AlgebraicClosure L/L)) : LocalPoints F L T :=
  letI := completionAlgebra ι E v
  letI := isScalarTower_completionAlgebra ι E v
  let k := AlgEquiv.restrictNormalHom ((q).adicCompletion E) s
  normProduct F T E L (ι.finite v) x D
    (fun t => Units.map (completionEmbeddingOfAlgHom (placeEmbedding ι E v)).toMonoidHom (z t)) k

omit [FiniteDimensional F E] in
private theorem finite_base (R : Representatives D) [Fintype (Gal(E/F) ⧸ (D).range)]
    (x : lattice F T E) (z : CompletionUnitCocycle v q) (s : Gal(AlgebraicClosure L/L)) :
    projected F T L (adeleFiniteEvaluation F v) (ι.finite v)
      (adelicLift F T E R x (finiteLift v q z)) s =
        finiteFormula T ι E v x z s := by
  let _ := completionAlgebra ι E v
  let _ := isScalarTower_completionAlgebra ι E v
  let π := (AlgEquiv.restrictNormalHom ((q).adicCompletion E) :
    Gal(AlgebraicClosure L/L) →* CompletionGalois v q)
  exact adelicLift_base F T E L (adeleFiniteEvaluation F v) (ι.finite v) R x (finiteLift v q z)
    π (finite_restrict ι E v)
    (fun a ha k l => finite_of_finite ι E v v a
      (fun he => ha ((mem_range_decompositionHom_iff v q a).mpr he)) (z (k, l)))
    (fun t => Units.map (completionEmbeddingOfAlgHom (placeEmbedding ι E v)).toMonoidHom (z t))
    (fun i => projectUnit_ofAdicCompletion ι E v (z i)) s

theorem finite_single (x : lattice F T E) (z : CompletionUnitCocycle v q)
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
    (hx : (∑ h : CompletionGalois v q, ρ (D h) x) = 0)
    (hz : IsFundamentalClass (padicField v).Carrier ((q).adicCompletion E)
      ((localRelativeClassFormation.{0} (residuePrime v)).choose.relative
        (padicField v) ((q).adicCompletion E)) (CompletionUnitCocycle.cohomologyClass z)) :
    ∃ b, ∃ hb : IsAdelicCocycle F T b, GivesValue T E x b hb ∧
      (∀ s, projected F T L (adeleFiniteEvaluation F v) (ι.finite v) b s =
        finiteFormula T ι E v x z s) ∧
      (∀ v' : HeightOneSpectrum (𝓞 F), v' ≠ v →
        IsLocalComponent F (v'.adicCompletion F) T (adeleFiniteEvaluation F v') (ι.finite v') b 1) ∧
      (∀ w : NumberField.InfinitePlace F, IsLocalComponent F w.Completion T
        (adeleInfiniteEvaluation F w) (ι.infinite w) b 1) := by
  let R := Representatives.choose (decompositionHom_injective v q)
  let _ := Fintype.ofFinite (Gal(E/F) ⧸ (D).range)
  obtain ⟨hb, hv⟩ := witness T E R x (finiteLift v q z) hs hx (finite_compatible v q z hz)
  refine ⟨adelicLift F T E R x (finiteLift v q z), hb, hv, finite_base T ι E v R x z, ?_, ?_⟩
  · intro v' h
    exact adelicLift_away F T E _ _ _ R x (finiteLift v q z) fun a k l =>
      finite_of_finite ι E v v' a (finitePlaceEquiv_ne_of_base_ne v v' q
        (localPlace ι E v') h a) (z (k, l))
  · intro w
    exact adelicLift_away F T E _ _ _ R x (finiteLift v q z) fun a k l =>
      infinite_of_finite ι E v w a (z (k, l))

end Finite

section Real

variable (w : NumberField.InfinitePlace F)
local notation "L" => w.Completion
local notation "H" => Gal(AlgebraicClosure w.Completion/w.Completion)
local notation "D" => realRestrictHom ι E w

private theorem project_two {G : Type} [Group G] {J M : Type} [CommGroup J] [CommGroup M]
    (p : J →* M) (u : J) (r : M) (hr : p u = r) (i : G × G) :
    p (twoCochain u i) = twoCochain r i := by
  unfold twoCochain
  split <;> simp [hr]

private theorem translate_two {G : Type} [Group G] {J M A : Type}
    [CommGroup J] [CommGroup M] [Group A] [MulDistribMulAction A J]
    (p : J →* M) (a : A) (u : J) (hu : p (a • u) = 1) (i : G × G) :
    p (a • twoCochain u i) = 1 := by
  unfold twoCochain
  split <;> simp [hu]

private theorem product_two {G X M U : Type} [Group G] [Fintype G] [CommMonoid M] [One U]
    (ev : X → U → M) (hev : ∀ t, ev t 1 = 1)
    (f : G → X) (x : X) (hf : f 1 = x) (u : U) (c : G) (hc : c ≠ 1)
    (h : ∀ g : G, g = 1 ∨ g = c)
    (k : G) :
    rowProduct ev f (twoCochain u) k = if k = 1 then 1 else ev x u := by
  unfold rowProduct
  have hcc : c * c = 1 := (h (c * c)).resolve_right fun he =>
    hc (mul_left_cancel (he.trans (mul_one c).symm))
  rcases h k with rfl | hk
  · simp [twoCochain, hev]
  rw [hk, Finset.prod_eq_single_of_mem c (Finset.mem_univ _)]
  · simp [twoCochain, hc, hcc, hf]
  · intro l _ hl
    simp [twoCochain, (h l).resolve_right hl, hev]

omit [FiniteDimensional F E] [IsGalois F E] in
private theorem project_sign :
    projectUnit F E _ (adeleInfiniteEvaluation F w) (ι.infinite w) (signIdele ι E w) = -1 := by
  rw [signIdele, projectUnit_ofCompletion]
  apply Units.ext
  change realCompletionToClosure ι E w (-1) = -1
  rw [map_neg, map_one]

omit [FiniteDimensional F E] [IsGalois F E] [NumberField E] in
private theorem normProduct_two {G : Type} [Group G] [Fintype G]
    (d : G →* Gal(E/F)) (x : lattice F T E) (c : G) (hc : c ≠ 1)
    (h : ∀ g : G, g = 1 ∨ g = c) (s : G) :
    normProduct F T E L (ι.infinite w) x d (twoCochain (-1)) s =
      if s = 1 then 1 else atEmbedding F T E L (ι.infinite w) x (-1) := by
  have h₀ : ρ (d 1) x = x := by rw [map_one, map_one, Module.End.one_apply]
  exact product_two (fun t a => atEmbedding F T E L (ι.infinite w) t a)
    (fun t => map_one (atEmbedding F T E L (ι.infinite w) t))
    (fun k => ρ (d k) x) x h₀ (-1) c hc h s

omit [FiniteDimensional F E] in
private theorem real_base [Fintype (Gal(AlgebraicClosure w.Completion/w.Completion))]
    (R : Representatives D) [Fintype (Gal(E/F) ⧸ (D).range)]
    (hw : w.IsReal) (x : lattice F T E) (s : H) :
    projected F T L (adeleInfiniteEvaluation F w) (ι.infinite w)
      (adelicLift F T E R x (twoCochain (signIdele ι E w))) s =
        if s = 1 then 1 else atEmbedding F T E L (ι.infinite w) x (-1) := by
  let p := projectUnit F E L (adeleInfiniteEvaluation F w) (ι.infinite w)
  refine (adelicLift_base F T E L (adeleInfiniteEvaluation F w) (ι.infinite w) R x
    (twoCochain (signIdele ι E w)) (MonoidHom.id H) (fun _ => rfl) ?_
    (twoCochain (-1)) (project_two p _ _ (project_sign ι E w)) s).trans ?_
  · intro a ha k l
    exact translate_two p a (signIdele ι E w) (infinite_of_infinite ι E w w a
      (fun he => ha (mem_real_range ι E w hw a he)) (-1)) (k, l)
  · exact normProduct_two T ι E w D x (closureConj w hw) (closureConj_ne_one w hw)
      (eq_one_or_eq_closureConj w hw) s

theorem real_single [Fintype (Gal(AlgebraicClosure w.Completion/w.Completion))]
    (hreal : RealFundamentalClassStatement.{0}) (hw : w.IsReal)
    (hc : (realPlace ι E w).IsComplex) (x : lattice F T E)
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
    (hx : (∑ h : H, ρ (D h) x) = 0) :
    ∃ b, ∃ hb : IsAdelicCocycle F T b, GivesValue T E x b hb ∧
      (∀ s, projected F T L (adeleInfiniteEvaluation F w) (ι.infinite w) b s =
        if s = 1 then 1 else atEmbedding F T E L (ι.infinite w) x (-1)) ∧
      (∀ v : HeightOneSpectrum (𝓞 F),
        IsLocalComponent F (v.adicCompletion F) T (adeleFiniteEvaluation F v) (ι.finite v) b 1) ∧
      (∀ w' : NumberField.InfinitePlace F, w' ≠ w → IsLocalComponent F w'.Completion T
        (adeleInfiniteEvaluation F w') (ι.infinite w') b 1) := by
  let R := Representatives.choose (real_restrict_injective ι E w hw hc)
  let _ := Fintype.ofFinite (Gal(E/F) ⧸ (D).range)
  let z := (twoCochain (signIdele ι E w) : H × H → Ideles E)
  obtain ⟨hb, hv⟩ := witness T E R x z hs hx (real_compatible ι E w hreal hw hc)
  refine ⟨adelicLift F T E R x z, hb, hv, real_base T ι E w R hw x, ?_, ?_⟩
  · intro v
    exact adelicLift_away F T E _ (adeleFiniteEvaluation F v) (ι.finite v) R x z fun a k l =>
      translate_two _ a (signIdele ι E w) (finite_of_infinite ι E v w a (-1)) (k, l)
  · intro w' h
    exact adelicLift_away F T E _ (adeleInfiniteEvaluation F w') (ι.infinite w') R x z fun a k l =>
      translate_two _ a (signIdele ι E w) (infinite_of_infinite ι E w w' a
        (infinitePlace_ne ι E w w' h a) (-1)) (k, l)

end Real

end Langlands.Stabilization.Elliptic.TorusTransfer
