import Langlands.Stabilization.Elliptic.AdelicTorusRealComparison
import Langlands.Stabilization.Elliptic.AdelicTorusFiniteFormula
import Langlands.Stabilization.Elliptic.AdelicTorusSingle
import Langlands.Stabilization.Elliptic.AdelicTorusDescent
import Langlands.Stabilization.Elliptic.TorusPlacePairing
import Langlands.Stabilization.Elliptic.TorusLocalCocharacter
import Langlands.ClassFieldTheory.Global.LocalClassExtension

/-! Comparison of the finite local pairing with single-place adelic transfer. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Multiplicative
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Stabilization.Elliptic.TorusTransfer

open Global Global.AdelicFunctoriality Global.CompletionPadic GroupScheme Galois GaloisCohomology
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global ClassFieldTheory.Local
open LocalTorusComparison GroupScheme.TorusPointsTensorGalois
open scoped Global.AdelicFunctoriality.FiniteExtension

set_option backward.isDefEq.respectTransparency false

attribute [local instance] isGalois_adicCompletion FiniteExtension.local_finite

section Normalization

variable {F : Type} [Field F] [NumberField F]

local instance finiteVal (v : Global.FinitePlace F) : ValuativeRel (v.adicCompletion F) :=
  FiniteCompletion.valuativeRel v
local instance finiteLocal (v : Global.FinitePlace F) : IsNonarchimedeanLocalField (v.adicCompletion F) :=
  FiniteCompletion.isNonarchimedeanLocalField v
local instance finiteChar (v : Global.FinitePlace F) : CharZero (v.adicCompletion F) :=
  charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective

variable {E : Type} [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
  (v : Global.FinitePlace F) (q : Global.FinitePlace E) [q.asIdeal.LiesOver v.asIdeal]

local notation "L" => v.adicCompletion F
local notation "P" => q.adicCompletion E
local notation "M" => AlgebraicClosure L

private theorem common_cocycle [Algebra P M] [IsScalarTower L P M] :
    ∃ z : CompletionUnitCocycle v q,
      Local.IsFiniteFundamentalClass L P M (CompletionUnitCocycle.cohomologyClass z) ∧
      IsFundamentalClass (padicField v).Carrier P
        ((localRelativeClassFormation.{0} (residuePrime v)).choose.relative (padicField v) P)
        (CompletionUnitCocycle.cohomologyClass z) := by
  obtain ⟨b, hb, _⟩ := (Local.finiteInvariantStatement L P M).2.2.1
  obtain ⟨z, hz⟩ := CompletionUnitCocycle.cohomologyClass_surjective v q b
  refine ⟨z, hz.symm ▸ hb, ?_⟩
  let I := localRelativeClassFormation.{0} (residuePrime v)
  have he := finiteInvariant_unitsTowerMap v P I.choose I.choose_spec.1 I.choose_spec.2.1.2.2.1 b
  rw [← unitsModuleContinuousEquiv_symm_relativeToContinuous] at he
  unfold IsFundamentalClass
  rw [hz, ← he, reciprocalClass, ← one_div]
  exact hb

end Normalization

section Transport

variable (F : Type) [Field F] [NumberField F] (L : Type) [Field L] [Algebra F L]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)

local notation "K" => AlgebraicClosure F
local notation "M" => AlgebraicClosure L
local notation "U" => atField F L T

variable (E P : Type) [Field E] [Field P] [Algebra F E] [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
  [Algebra L P] [Algebra P (AlgebraicClosure L)] [IsScalarTower L P (AlgebraicClosure L)]
  [IsGalois F E] [IsGalois L P]
  (hT : IsTorus T.toGrp) (hs : IsSplitTorus (baseChanged F E T).toGrp)
  (ht : IsSplitTorus (baseChanged L P (atField F L T)).toGrp)
  (d : Gal(P/L) →* Gal(E/F))
  (hd : ∀ s : Gal((AlgebraicClosure L)/L),
    AlgEquiv.restrictNormalHom E (decompositionMonoidHom L j s) =
      d (AlgEquiv.restrictNormalHom P s))

local notation "C" => chart F L T j hT
local notation "A" => cocharacterLattice.towerExtension F E K T
local notation "B" => cocharacterLattice.towerExtension L P M U
local notation "ρ" => cocharacterLattice.galoisRepresentation F E T
local notation "τ" => cocharacterLattice.galoisRepresentation L P U

include hs ht hd in
private theorem match_action (x : lattice F T E) (u : cocharacterLattice (baseChanged L P U))
    (hx : C (A x) = B u) (g : Gal(P/L)) :
    C (A (ρ (d g) x)) = B (τ g u) := by
  obtain ⟨s, rfl⟩ := AlgEquiv.restrictNormalHom_surjective M g
  let t := decompositionMonoidHom L j s
  rw [← hd]
  refine (congrArg (C) (cocharacterLattice.towerExtension_galois F E K T hs _ t
    (fun a => (t.restrictNormal_commutes E a).symm) x)).trans ?_
  refine (LinearMap.congr_fun ((C).isIntertwining' s) (A x)).trans ?_
  refine (congrArg (torusAction L M U s) hx).trans ?_
  exact (cocharacterLattice.towerExtension_galois L P M U ht _ s
    (fun a => (s.restrictNormal_commutes P a).symm) u).symm

private theorem transport_sum {X Y Z I : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Fintype I] (f : X →+ Z) (hf : Function.Injective f) (g : Y →+ Z)
    (a : I → X) (b : I → Y) (h : ∀ i, f (a i) = g (b i)) (hb : ∑ i, b i = 0) :
    ∑ i, a i = 0 := by
  apply hf
  rw [map_sum, map_zero, Finset.sum_congr rfl (fun i _ => h i), ← map_sum, hb, map_zero]

include hs ht hd in
private theorem match_norm [Fintype Gal(P/L)] (u : cocharacterLattice (baseChanged L P U))
    (hu : (∑ g : Gal(P/L), τ g u) = 0) :
    ∃ x : lattice F T E, C (A x) = B u ∧ (∑ g : Gal(P/L), ρ (d g) x) = 0 := by
  obtain ⟨t, ht'⟩ := (C).surjective (B u)
  obtain ⟨x, rfl⟩ := (cocharacterLattice.towerExtension_bijective F E K T hs).2 t
  refine ⟨x, ht', ?_⟩
  exact transport_sum ((C).toLinearEquiv.toAddEquiv.toAddMonoidHom.comp (A))
    ((C).injective.comp (cocharacterLattice.towerExtension_bijective F E K T hs).1)
    (B) (fun g => ρ (d g) x) (fun g => τ g u)
    (match_action F L T j E P hT hs ht d hd x u ht') hu

private theorem prod_row {X Y V W G : Type} [CommMonoid V] [CommMonoid W] [Group G] [Fintype G]
    (e : V ≃* W) (ev : X → Y → V) (f : G → X) (z : G × G → Y)
    (k : G) (b : G → W) (h : ∀ l, e (ev (f (k * l)) (z (k, l))) = b l) :
    e (rowProduct ev f z k) = ∏ l, b l := by
  rw [rowProduct, map_prod]
  exact Finset.prod_congr rfl fun i _ => h i

omit [Algebra P (AlgebraicClosure L)] [IsScalarTower L P (AlgebraicClosure L)] [IsGalois L P] in
private theorem eval_product (R : Type) [Field R] [Algebra L R] [Algebra P R] [IsScalarTower L P R]
    (S : CommGroupScheme (Spec (CommRingCat.of L))) {G : Type} [Fintype G]
    (u : G → Additive Pˣ) (b : G → cocharacterLattice (baseChanged L P S)) :
    (∏ l, evalTop L R S (cocharacterLattice.towerExtension L P R S (b l))
      (Units.map (algebraMap P R).toMonoidHom (u l).toMul)) =
        intrinsicProduct L P R S u b := by
  unfold evalTop evalOn intrinsicProduct
  rfl

omit [IsGalois L P] in
private theorem map_row
    (S : CommGroupScheme (Spec (CommRingCat.of L))) {X V G : Type}
    [CommMonoid V] [Group G] [Fintype G]
    (e : V ≃* Lie.AffinePoints S.toGrp M) (ev : X → Mˣ → V)
    (f : G → X) (z : G × G → Additive Pˣ) (k : G) (b : G → cocharacterLattice (baseChanged L P S))
    (h : ∀ g a, e (ev (f g) a) =
      evalTop L M S (cocharacterLattice.towerExtension L P M S (b g)) a) :
    e (rowProduct ev f (fun t => Units.map (algebraMap P M).toMonoidHom (z t).toMul) k) =
      intrinsicProduct L P M S (fun l => z (k, l)) (fun l => b (k * l)) := by
  refine Eq.trans ?_ (eval_product L P M S (fun l => z (k, l)) (fun l => b (k * l)))
  exact prod_row e ev f _ k _ fun l => h (k * l) _

omit [IsGalois F E] in
private theorem point_value [NumberField E] (x : lattice F T E) (a : Mˣ) :
    pointEquiv F L T (atEmbedding F T E L j x a) = evalTop L M U (C (A x)) a :=
  pointEquiv_value F E L T j hT x a

omit [NumberField F] [IsGalois F E] [IsGalois L P] in
private theorem point_row [NumberField E] {G : Type} [Group G] [Fintype G]
    (f : G → lattice F T E) (z : G × G → Additive Pˣ) (k : G)
    (b : G → cocharacterLattice (baseChanged L P U))
    (h : ∀ g t, t = f g → ∀ a, pointEquiv F L T (atEmbedding F T E L j t a) =
      evalTop L M U (B (b g)) a) :
    pointEquiv F L T (rowProduct (fun t a => atEmbedding F T E L j t a) f
      (fun t => Units.map (algebraMap P M).toMonoidHom (z t).toMul) k) =
        intrinsicProduct L P M U (fun l => z (k, l)) (fun l => b (k * l)) :=
  map_row L P U (pointEquiv F L T) (fun t a => atEmbedding F T E L j t a) f z k b
    (fun g => h g (f g) rfl)

omit [NumberField F] [IsGalois F E] in
private theorem norm_row [NumberField E] {G : Type} [Group G] [Fintype G]
    (x : lattice F T E) (δ : G →* Gal(E/F)) (z : G × G → Mˣ) (k : G) :
    normProduct F T E L j x δ z k =
      rowProduct (fun t a => atEmbedding F T E L j t a) (fun g => ρ (δ g) x) z k := rfl

omit [NumberField F] [IsGalois F E] [IsGalois L P] in
private theorem point_norm [NumberField E] {G : Type} [Group G] [Fintype G]
    (x : lattice F T E) (δ : G →* Gal(E/F)) (z : G × G → Additive Pˣ) (k : G)
    (f : G → lattice F T E) (hf : f = fun g => ρ (δ g) x)
    (b : G → cocharacterLattice (baseChanged L P U))
    (h : ∀ g t, t = f g → ∀ a, pointEquiv F L T (atEmbedding F T E L j t a) =
      evalTop L M U (B (b g)) a) :
    pointEquiv F L T (normProduct F T E L j x δ
      (fun t => Units.map (algebraMap P M).toMonoidHom (z t).toMul) k) =
        intrinsicProduct L P M U (fun l => z (k, l)) (fun l => b (k * l)) := by
  refine Eq.trans ?_ (point_row F L T j E P f z k b h)
  rw [hf]
  exact congrArg (pointEquiv F L T) (norm_row F L T j E x δ _ k)

omit [NumberField F] [IsGalois F E] [IsGalois L P] in
private theorem point_norm_automorphism [NumberField E] [Fintype Gal(P/L)]
    (x : lattice F T E) (z : Gal(P/L) × Gal(P/L) → Additive Pˣ) (k : Gal(P/L))
    (b : Gal(P/L) → cocharacterLattice (baseChanged L P U))
    (h : ∀ g t, t = ρ (d g) x → ∀ a, pointEquiv F L T (atEmbedding F T E L j t a) =
      evalTop L M U (B (b g)) a) :
    pointEquiv F L T (normProduct F T E L j x d
      (fun t => Units.map (algebraMap P M).toMonoidHom (z t).toMul) k) =
        intrinsicProduct L P M U (fun l => z (k, l)) (fun l => b (k * l)) :=
  point_norm F L T j E P x d z k (fun g => ρ (d g) x) rfl b h

include hs ht hd in
private theorem match_point [NumberField E]
    (x : lattice F T E) (u : cocharacterLattice (baseChanged L P U))
    (hx : C (A x) = B u) (g : Gal(P/L)) (a : Mˣ) :
    pointEquiv F L T (atEmbedding F T E L j (ρ (d g) x) a) =
      evalTop L M U (B (τ g u)) a :=
  (point_value F L T j E hT (ρ (d g) x) a).trans
    (congrArg (fun t => evalTop L M U t a)
      (match_action F L T j E P hT hs ht d hd x u hx g))

include hs ht hd in
private theorem match_product [NumberField E] [Fintype Gal(P/L)]
    (x : lattice F T E) (u : cocharacterLattice (baseChanged L P U))
    (hx : C (A x) = B u) (z : Gal(P/L) × Gal(P/L) → Additive Pˣ) (k : Gal(P/L)) :
    pointEquiv F L T (normProduct F T E L j x d
      (fun t => Units.map (algebraMap P M).toMonoidHom (z t).toMul) k) =
        intrinsicProduct L P M U (fun l => z (k, l)) (fun l => τ (k * l) u) := by
  refine point_norm_automorphism F L T j E P d x z k (fun g => τ g u) ?_
  intro g t ht'
  subst t
  exact match_point F L T j E P hT hs ht d hd x u hx g

end Transport

section Finite

open TransferFactor.Global

attribute [local instance] finiteVal finiteLocal finiteChar

variable (F : Type) [Field F] [NumberField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (emb : PlaceEmbeddings F (AlgebraicClosure F))
    (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E]
    [FiniteDimensional F E] (v : Global.FinitePlace F)

local notation "q" => localPlace emb E v
local notation "L" => v.adicCompletion F
local notation "P" => HeightOneSpectrum.adicCompletion E q
local notation "M" => AlgebraicClosure L
local notation "U" => atField F L T
local notation "j" => emb.finite v
local notation "D" => FundamentalClass.decompositionHom v q
local notation "C" => chart F L T j hT
local notation "A" => cocharacterLattice.towerExtension F E (AlgebraicClosure F) T

set_option maxHeartbeats 600000 in
include hT in
private theorem finite_at_level (hs : IsSplitTorus (baseChanged F E T).toGrp)
    (κ : fixedDual (geometricAction F T)) (y : LocalTorusH1 F L T) (r : ℂˣ)
    (χ : fixedDual (torusAction L M U))
    (hχ : ∀ t, χ.val (ofAdd (C t)) = κ.val (ofAdd t))
    (hr : HasTorusValue L M U χ (classEquiv F L T y) r) :
    ∃ b, ∃ hb : IsAdelicCocycle F T b,
      HasAdelicTorusValue F T (reduction F T b hb) κ r ∧
      IsLocalComponent F L T (adeleFiniteEvaluation F v) j b y ∧
      (∀ v' : Global.FinitePlace F, v' ≠ v →
        IsLocalComponent F (v'.adicCompletion F) T (adeleFiniteEvaluation F v') (emb.finite v') b 1) ∧
      (∀ w : NumberField.InfinitePlace F, IsLocalComponent F w.Completion T
        (adeleInfiniteEvaluation F w) (emb.infinite w) b 1) := by
  let := GaloisCohomology.completionAlgebra emb E v
  have := isScalarTower_completionAlgebra emb E v
  have ht : IsSplitTorus (baseChanged L P U).toGrp :=
    (IsSplitTorus.baseChange_fieldTower_iff F L P T.toGrp).mp
      (hs.baseChange_fieldTower F E P T.toGrp)
  obtain ⟨z, hz, hz'⟩ := common_cocycle v q
  obtain ⟨u, hu, hv, c, hc, hy, he⟩ := finite_norm L P M U (local_isTorus F L T hT) ht
    (CompletionUnitCocycle.toCocycle₂ z) hz χ _ r hr
  obtain ⟨x, hx, hn⟩ := match_norm F L T j E P hT hs ht D (finite_restrict emb E v) u hu
  obtain ⟨b, hb, hg, hp, hf, hi⟩ := finite_single T emb E v x z hs hn hz'
  refine ⟨b, hb, ?_, ?_, hf, hi⟩
  · have hv' : κ.val (ofAdd (A x)) = r :=
      (hχ (A x)).symm.trans ((congrArg (fun t => χ.val (ofAdd t)) hx).trans hv)
    rw [← hv']
    exact hg κ
  · apply local_of_intrinsic_projected F T L j _ b y c hc hy
    intro s
    refine (congrArg (pointEquiv F L T) (hp s)).trans (Eq.trans ?_ (he s).symm)
    exact match_product F L T j E P hT hs ht D (finite_restrict emb E v) x u hx
      (CompletionUnitCocycle.toCocycle₂ z).val (s.restrictNormal P)

set_option maxHeartbeats 600000 in
/-- Lift a prescribed finite pairing value for an arbitrary system of embeddings. -/
theorem finite_comparison_at (hT : IsTorus T.toGrp)
    (κ : fixedDual (geometricAction F T)) (i : Embeddings F) (v : Global.FinitePlace F)
    (y : LocalTorusH1 F (v.adicCompletion F) T) (r : ℂˣ)
    (h : PairsAt T i κ (.inr v) (classEquiv F (v.adicCompletion F) T y) r) :
    ∃ b, ∃ hb : IsAdelicCocycle F T b,
      HasAdelicTorusValue F T (reduction F T b hb) κ r ∧
      IsLocalComponent F (v.adicCompletion F) T (adeleFiniteEvaluation F v) (i (.inr v)) b y ∧
      (∀ v' : Global.FinitePlace F, v' ≠ v →
        IsLocalComponent F (v'.adicCompletion F) T (adeleFiniteEvaluation F v') (i (.inr v')) b 1) ∧
      (∀ w : NumberField.InfinitePlace F, IsLocalComponent F w.Completion T
        (adeleInfiniteEvaluation F w) (i (.inl w)) b 1) := by
  obtain ⟨χ, hχ, hr⟩ := h
  obtain ⟨E, _, hs⟩ := AdelicLocalization.split_larger F T hT ⊥
  have : NumberField E := NumberField.of_module_finite F E
  let e : PlaceEmbeddings F (AlgebraicClosure F) := ⟨fun p => i (.inr p), fun w => i (.inl w)⟩
  exact finite_at_level F T hT e E.1 v hs κ y r χ hχ hr

/-- A finite local pairing value occurs on the reduction of an adelic class
supported just at that place. -/
theorem finite_comparison (hT : IsTorus T.toGrp)
    (κ : fixedDual (geometricAction F T)) (v : Global.FinitePlace F)
    (y : LocalTorusH1 F (v.adicCompletion F) T) (r : ℂˣ)
    (h : PairsAt T (standardEmbeddings F) κ (.inr v) (classEquiv F (v.adicCompletion F) T y) r) :
    ∃ a, (Pi.mulSingle v y, 1, a) ∈ graph F T ∧ HasAdelicTorusValue F T a κ r := by
  obtain ⟨b, hb, hv, hp, hf, hi⟩ :=
    finite_comparison_at F T hT κ (standardEmbeddings F) v y r h
  refine ⟨reduction F T b hb, ⟨b, hb, ?_, fun w => hi w.val, rfl⟩, hv⟩
  intro w
  change IsFiniteComponent F T w b ((Pi.mulSingle v y : FiniteFamily F T) w)
  by_cases hw : w = v
  · subst w
    rw [Pi.mulSingle_eq_same]
    exact hp
  · rw [Pi.mulSingle_eq_of_ne hw]
    exact hf w hw

end Finite

end Langlands.Stabilization.Elliptic.TorusTransfer
