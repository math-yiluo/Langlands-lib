import Langlands.Shimura.PEL.HarrisTaylorCMBettiCompletedTransport
import Langlands.Shimura.PEL.HarrisTaylorCMBettiSheafSections
import Langlands.Cohomology.TopologicalCohomologyScalars

/-! # Completed Betti coefficient sheaves and their transporter maps -/

noncomputable section

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Global AdelicFunctoriality Langlands.Shimura.Coefficients
open Langlands.Cohomology.TopologicalDerivedSections

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Langlands.Global.FinitePlace ℚ) (U : SmallCMLevel D)

variable (l : FinitePlacesAbove K p)

local notation "S" => FiniteCompletion K l.1
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "diag" => D.rationalInvolution.finiteAdelicDiagonal
local notation "Sh" => cmHarrisComplexPoints D C U
local notation "q" => cmHarrisComplexProjection D C U
set_option hygiene false in
local notation "Q(" O ")" => q ⁻¹' (O : Set Sh)

/-- Completed Betti frame sections with their actual restrictions. -/
def cmHarrisCompletedBettiPresheaf : TopCat.Presheaf (ModuleCat.{0} S) Sh where
  obj O := ModuleCat.of S (cmHarrisCompletedBettiLocalSections D C ρ p U l O.unop)
  map b := ModuleCat.ofHom (cmHarrisCompletedBettiLocalSectionsRestrict D C ρ p U l _ b.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

local notation "P" => cmHarrisCompletedBettiPresheaf D C ρ p U l

private def preimageOpen (O : Opens Sh) : Opens (C.Domain × Gf) :=
  ⟨Q(O), O.isOpen.preimage (continuous_cmHarrisComplexProjection D C U)⟩

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- The completed Betti frame sections glue pointwise on the inverse images
of an open cover of the level. -/
theorem cmHarrisCompletedBettiPresheaf_isSheaf : TopCat.Presheaf.IsSheaf P := by
  classical
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing P).mpr ?_
  intro ι O s hs
  let T : Opens Sh := iSup O
  have covers (x : Q(T)) : ∃ i : ι, q x.val ∈ O i := Opens.mem_iSup.mp x.property
  let chooseOpen (x : Q(T)) := Classical.choose (covers x)
  let value (x : Q(T)) : S ⊗[K] W :=
    (s (chooseOpen x)).val ⟨x.val, Classical.choose_spec (covers x)⟩
  have value_eq (x : Q(T)) (i : ι) (hx : q x.val ∈ O i) :
      value x = (s i).val ⟨x.val, hx⟩ := by
    let y : Q(O (chooseOpen x) ⊓ O i) := ⟨x.val, Classical.choose_spec (covers x), hx⟩
    exact congrArg (fun t : (P).obj (Opposite.op (O (chooseOpen x) ⊓ O i)) => t.val y)
      (hs (chooseOpen x) i)
  have hLC : IsLocallyConstant value := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    let i := chooseOpen x
    let x' : Q(O i) := ⟨x.val, Classical.choose_spec (covers x)⟩
    let incl : Q(O i) → Q(T) := Set.inclusion (Set.preimage_mono (le_iSup O i))
    have hle : preimageOpen D C U (O i) ≤ preimageOpen D C U T :=
      fun z hz => (le_iSup O i : O i ≤ iSup O) hz
    have hIncl : IsOpenEmbedding incl := Opens.isOpenEmbedding_of_le hle
    obtain ⟨V, hV, hxV, hv⟩ := (s i).property.1.exists_open x'
    refine ⟨incl '' V, hIncl.isOpenMap _ hV, ⟨x', hxV, rfl⟩, ?_⟩
    rintro y ⟨y', hy', rfl⟩
    rw [value_eq (incl y') i y'.property, value_eq x i x'.property]
    exact hv y' hy'
  let t : (P).obj (Opposite.op T) := ⟨value, hLC, by
    intro x y γ g hg h₁ h₂
    obtain ⟨i, hi⟩ := covers x
    have hxy : q x.val = q y.val :=
      (LevelSpace.mk_eq_mk (ι := diag) _ _ _).mpr ⟨γ, g, hg, h₁, h₂⟩
    have hj : q y.val ∈ O i := hxy ▸ hi
    rw [value_eq x i hi, value_eq y i hj]
    exact (s i).property.2 ⟨x.val, hi⟩ ⟨y.val, hj⟩ γ g hg h₁ h₂⟩
  refine ⟨t, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext x
    exact value_eq ⟨x.val, le_iSup O i x.property⟩ i x.property
  · intro t' ht'
    apply Subtype.ext
    funext x
    obtain ⟨i, hi⟩ := covers x
    have h := congrArg (fun r : (P).obj (Opposite.op (O i)) => r.val ⟨x.val, hi⟩) (ht' i)
    exact h.trans (value_eq x i hi).symm

/-- The module sheaf of completed Betti sections on a small Harris level. -/
def cmHarrisCompletedBettiSheaf : TopCat.Sheaf (ModuleCat.{0} S) Sh :=
  ⟨P, cmHarrisCompletedBettiPresheaf_isSheaf D C ρ p U l⟩

variable {V : SmallCMLevel D} {U}

set_option hygiene false in
local notation "completedSheaf(" W ")" => cmHarrisCompletedBettiSheaf D C ρ p W l
set_option hygiene false in
local notation "restrictSheaf(" T ")" =>
  Langlands.Sheaf.RestrictScalarsSheaf.functor (X := cmHarrisComplexPoints D C T) (algebraMap K S)

/-- Transport of the completed coefficient sheaf in the direct-image convention. -/
def cmHarrisCompletedBettiPushforwardMap (b : V ⟶ U) :
    completedSheaf(U) ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} S)
      ((cmHarrisComplexPointTower D C).map b)).obj completedSheaf(V) where
  hom :=
    { app O := ModuleCat.ofHom (cmHarrisCompletedBettiLocalSectionsPullback D C ρ p b O.unop l)
      naturality := by intros; rfl }

private def rationalPresheafToCompleted (U : SmallCMLevel D) :
    cmHarrisLocalSystemPresheaf D C ρ U ⟶ ((restrictSheaf(U)).obj completedSheaf(U)).obj where
  app O := by
    let f := cmHarrisRationalBettiToCompleted D C ρ p U l O.unop
    letI : Module K ((completedSheaf(U)).obj.obj O) :=
      Module.compHom ((completedSheaf(U)).obj.obj O) (algebraMap K S)
    exact ModuleCat.ofHom
      { toFun := f
        map_add' := f.map_add
        map_smul' c s := by
          change f (c • s) = (algebraMap K S c) • f s
          apply Subtype.ext
          funext x
          change (1 : S) ⊗ₜ[K] (c • s.val x) = (algebraMap K S c) • ((1 : S) ⊗ₜ[K] s.val x)
          rw [← TensorProduct.smul_tmul c (1 : S) (s.val x), TensorProduct.smul_tmul',
            Algebra.smul_def c (1 : S)]
          rfl }
  naturality := by intros; rfl

/-- Rational sections map into completed sections by tensoring their values
in the coefficient frame. -/
def cmHarrisRationalBettiSheafToCompleted (U : SmallCMLevel D) :
    cmHarrisLocalSystem D C ρ U ⟶ (restrictSheaf(U)).obj completedSheaf(U) where
  hom := (cmHarrisLocalSystemPresheafIso D C ρ U).hom ≫ rationalPresheafToCompleted D C ρ p l U

set_option hygiene false in
local notation "qmap(" T ")" => cmHarrisRationalBettiSheafToCompleted D C ρ p l T

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- The pointwise rational-to-completed coefficient map commutes with the
published Betti transporter maps. -/
theorem cmHarrisRationalBettiSheafToCompleted_pushforward (b : V ⟶ U) :
    qmap(U) ≫ (restrictSheaf(U)).map (cmHarrisCompletedBettiPushforwardMap D C ρ p l b) =
      cmHarrisLocalSystemPushforwardMap D C ρ b ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} K) ((cmHarrisComplexPointTower D C).map b)).map
          qmap(V) := by
  let e (Z : SmallCMLevel D) := cmHarrisLocalSystemPresheafIso D C ρ Z
  let F (Z : SmallCMLevel D) := rationalPresheafToCompleted D C ρ p l Z
  let f := TopCat.Presheaf.pushforward (ModuleCat.{0} K) ((cmHarrisComplexPointTower D C).map b)
  let bK := cmHarrisLocalSystemPushforwardMap D C ρ b
  let bS := (restrictSheaf(U)).map (cmHarrisCompletedBettiPushforwardMap D C ρ p l b)
  let β := cmHarrisLocalPresheafPullback D C ρ b
  have hfac : (e U).inv ≫ bK.hom = β ≫ f.map (e V).inv :=
    cmHarrisLocalSystemPushforwardMap_fac D C ρ b
  have hq (Z : SmallCMLevel D) : (e Z).inv ≫ (qmap(Z)).hom = F Z :=
    Iso.inv_hom_id_assoc (e Z) _
  apply ObjectProperty.hom_ext
  change (qmap(U)).hom ≫ bS.hom = bK.hom ≫ f.map (qmap(V)).hom
  apply (cancel_epi (e U).inv).mp
  simp only [← Category.assoc, hfac, hq]
  rw [Category.assoc, ← f.map_comp, hq]
  apply NatTrans.ext
  funext O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact (cmHarrisRationalBettiToCompleted_pullback D C ρ p b O.unop l s).symm

set_option hygiene false in
local notation "transport(" b ")" => (cmHarrisComplexPointTower D C).map b

/-- Inverse-image coefficient map of the completed Betti sheaves. -/
def cmHarrisCompletedBettiPullbackMap (b : V ⟶ U) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} S) transport(b)).obj completedSheaf(U) ⟶
      completedSheaf(V) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} S) transport(b)).homEquiv _ _).symm
    (cmHarrisCompletedBettiPushforwardMap D C ρ p l b)

/-- Scalar extension in Betti cohomology induced by tensoring the
values of the rational coefficient sheaf. -/
def cmHarrisRationalBettiCohomologyToCompleted (U : SmallCMLevel D) (i : ℕ) :
    (ModuleCat.extendScalars (algebraMap K S)).obj (cmHarrisBettiCohomology D C ρ U i) ⟶
      (ordinaryCohomology (cmHarrisComplexPoints D C U) S i).obj completedSheaf(U) :=
  cohomologyScalarExtensionMap (algebraMap K S) _ i qmap(U)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- The scalar-extension map on rational Betti cohomology commutes
with transporter pullbacks. -/
theorem cmHarrisRationalBettiCohomologyToCompleted_pullback (b : V ⟶ U) (i : ℕ) :
    (ModuleCat.extendScalars (algebraMap K S)).map
        (cohomologyPullbackMap K transport(b) i (cmHarrisLocalSystemPullbackMap D C ρ b)) ≫
      cmHarrisRationalBettiCohomologyToCompleted D C ρ p l V i =
    cmHarrisRationalBettiCohomologyToCompleted D C ρ p l U i ≫
      cohomologyPullbackMap S transport(b) i (cmHarrisCompletedBettiPullbackMap D C ρ p l b) := by
  let a := cmHarrisLocalSystemPullbackMap D C ρ b
  let c := cmHarrisCompletedBettiPullbackMap D C ρ p l b
  apply cohomologyScalarExtensionMap_pullback (algebraMap K S) transport(b) i a c qmap(U) qmap(V)
  let adjK := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) transport(b)
  let adjS := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} S) transport(b)
  apply (adjK.homEquiv _ _).injective
  rw [adjK.homEquiv_naturality_left, adjK.homEquiv_naturality_right]
  change qmap(U) ≫ adjK.homEquiv _ _
        ((adjK.homEquiv _ ((restrictSheaf(V)).obj completedSheaf(V))).symm ((restrictSheaf(U)).map
          (adjS.homEquiv _ _ ((adjS.homEquiv _ _).symm
            (cmHarrisCompletedBettiPushforwardMap D C ρ p l b))))) =
      adjK.homEquiv _ _ ((adjK.homEquiv _ _).symm
        (cmHarrisLocalSystemPushforwardMap D C ρ b)) ≫
          (TopCat.Sheaf.pushforward (ModuleCat.{0} K) transport(b)).map qmap(V)
  simp only [Equiv.apply_symm_apply]
  exact cmHarrisRationalBettiSheafToCompleted_pushforward D C ρ p l b

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
