import Langlands.Geometry.Building.KPMoyPrasadUnramifiedProductProof
import Langlands.Geometry.Building.KPMoyPrasadLieClassDescent
import Langlands.Geometry.Building.KPMoyPrasadProductLift
import Langlands.Geometry.Building.RootBuildingGaloisFieldExtension
import Langlands.GroupScheme.UnramifiedIntegralCosetDescentRational
import Langlands.GroupScheme.IntegralModelReduction
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction

/-! # Existence and uniqueness of the specified product Moy–Prasad comparison -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

open MoyPrasadPieceAssembly (exists_ofAdd_mk_eq)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

open Lean Meta Elab Tactic in
/-- Delta-expand the constants `cs` in `e` and replace every auxiliary proof constant (one whose
last name component starts with `_proof_`, as produced when nested proofs are abstracted out of a
definition body) by its value. -/
private def unfoldAuxProofs (cs : Array Name) (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let e ← if cs.isEmpty then pure e else deltaExpand e cs.contains
  Core.transform e (pre := fun e => do
    let .const n us := e.getAppFn | return .continue
    let .str _ str := n | return .continue
    unless str.startsWith "_proof_" do return .continue
    let some (.thmInfo info) := env.find? n | return .continue
    return .visit ((info.value.instantiateLevelParams info.levelParams us).beta e.getAppArgs))

open Lean Meta Elab Tactic in
/-- `unfold_aux_proofs c₁ … cₙ at h ⊢` delta-expands the definitions `cᵢ` and replaces auxiliary
proof constants by their values, in the given hypotheses and goal. The result is
definitionally equal and is installed without an elaborator check; the kernel checks it. Proof
terms elaborated in this file then agree syntactically with those inside the statement
definitions, so that later unification does not unfold the reducible scalar extensions. -/
local elab "unfold_aux_proofs" cs:(ppSpace colGt ident)* loc?:(ppSpace Lean.Parser.Tactic.location)? :
    tactic => do
  let names ← cs.mapM fun c => realizeGlobalConstNoOverloadWithInfo c
  let loc := (loc?.map expandLocation).getD (.targets #[] true)
  withLocation loc
    (atLocal := fun fvarId => liftMetaTactic1 fun mvarId => do
      let ty ← instantiateMVars (← fvarId.getType)
      let ty' ← unfoldAuxProofs names ty
      if ty == ty' then return some mvarId
      return some (← mvarId.replaceLocalDeclDefEq fvarId ty'))
    (atTarget := liftMetaTactic1 fun mvarId => do
      let ty ← instantiateMVars (← mvarId.getType)
      let ty' ← unfoldAuxProofs names ty
      if ty == ty' then return some mvarId
      return some (← mvarId.replaceTargetDefEq ty'))
    (failed := fun _ => throwError "unfold_aux_proofs made no progress")

section Descent

variable {Γ₀ Γ M₀ M : Type*} [Group Γ₀] [Group Γ] [AddCommGroup M₀] [AddCommGroup M]
  {J₀ J₀' : Subgroup Γ₀} {J J' : Subgroup Γ} {A₀ B₀ : AddSubgroup M₀} {A B : AddSubgroup M}
  {f : Γ₀ →* Γ} {d : M₀ →+ M}

private theorem ofAdd_mk_eq_iff_sub_mem (X Y : A) :
    Multiplicative.ofAdd (QuotientAddGroup.mk X : A ⧸ B.addSubgroupOf A) =
      Multiplicative.ofAdd (QuotientAddGroup.mk Y) ↔ (X : M) - Y ∈ B := by
  rw [Multiplicative.ofAdd.injective.eq_iff, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub]

/-- Two representatives have the same class downstairs once their images have the same
class upstairs, when the depth-`s` lattice is reflected. -/
private theorem mk_eq_of_mk_map_eq (hd : ∀ X ∈ A₀, d X ∈ A)
    (hB : ∀ X ∈ A₀, d X ∈ B ↔ X ∈ B₀) (X Y : A₀)
    (hXY : (QuotientAddGroup.mk ⟨d X, hd X X.2⟩ : A ⧸ B.addSubgroupOf A) =
      QuotientAddGroup.mk ⟨d Y, hd Y Y.2⟩) :
    (QuotientAddGroup.mk X : A₀ ⧸ B₀.addSubgroupOf A₀) = QuotientAddGroup.mk Y := by
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf] at hXY ⊢
  rw [AddSubgroup.coe_sub]
  refine (hB _ (A₀.sub_mem X.2 Y.2)).1 ?_
  rw [map_sub]
  exact hXY

/-- A homomorphism upstairs whose values on extended points are classes of extended
representatives descends to a homomorphism with the same square. -/
private theorem exists_commutes_of_lift (hf : ∀ g ∈ J₀, f g ∈ J) (hd : ∀ X ∈ A₀, d X ∈ A)
    (hB : ∀ X ∈ A₀, d X ∈ B ↔ X ∈ B₀) (φK : MoyPrasadHom J A B)
    (hlift : ∀ g : J₀, ∃ Y : A₀, φK ⟨f g, hf g g.2⟩ =
      Multiplicative.ofAdd (QuotientAddGroup.mk ⟨d Y, hd Y Y.2⟩)) :
    ∃ φ : MoyPrasadHom J₀ A₀ B₀, MoyPrasadHom.Commutes f d φ φK := by
  classical
  choose Y hY using hlift
  have hclass (g : J₀) (X : A₀) (hX : φK ⟨f g, hf g g.2⟩ =
      Multiplicative.ofAdd (QuotientAddGroup.mk ⟨d X, hd X X.2⟩)) :
      (QuotientAddGroup.mk X : A₀ ⧸ B₀.addSubgroupOf A₀) = QuotientAddGroup.mk (Y g) :=
    mk_eq_of_mk_map_eq hd hB X (Y g) (Multiplicative.ofAdd.injective (hX.symm.trans (hY g)))
  refine ⟨MonoidHom.mk' (fun g => Multiplicative.ofAdd (QuotientAddGroup.mk (Y g))) ?_, ?_⟩
  · intro g₁ g₂
    have hX : φK ⟨f (g₁ * g₂ : J₀), hf _ (g₁ * g₂).2⟩ = Multiplicative.ofAdd
        (QuotientAddGroup.mk ⟨d (Y g₁ + Y g₂ : A₀), hd _ (Y g₁ + Y g₂).2⟩) := by
      have he : (⟨f (g₁ * g₂ : J₀), hf _ (g₁ * g₂).2⟩ : J) =
          ⟨f g₁, hf g₁ g₁.2⟩ * ⟨f g₂, hf g₂ g₂.2⟩ :=
        Subtype.ext (by simp only [Subgroup.coe_mul, map_mul])
      rw [he, map_mul, hY, hY, ← ofAdd_add, ← QuotientAddGroup.mk_add]
      exact congrArg (fun Z : A => Multiplicative.ofAdd (QuotientAddGroup.mk Z :
        A ⧸ B.addSubgroupOf A)) (Subtype.ext (by simp only [AddSubgroup.coe_add, map_add]))
    change Multiplicative.ofAdd (QuotientAddGroup.mk (Y (g₁ * g₂))) =
      Multiplicative.ofAdd (QuotientAddGroup.mk (Y g₁)) *
        Multiplicative.ofAdd (QuotientAddGroup.mk (Y g₂))
    rw [← hclass _ _ hX, ← ofAdd_add, ← QuotientAddGroup.mk_add]
  · intro g g' hg X Z hZ hX
    obtain rfl : g' = ⟨f g, hf g g.2⟩ := Subtype.ext hg
    rw [hY g]
    change Multiplicative.ofAdd (QuotientAddGroup.mk (Y g)) =
      Multiplicative.ofAdd (QuotientAddGroup.mk X) at hX
    have h1 := Multiplicative.ofAdd.injective hX
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub] at h1
    apply congrArg Multiplicative.ofAdd
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub, hZ]
    change d (Y g) - d X ∈ B
    rw [← map_sub]
    exact (hB _ (A₀.sub_mem (Y g).2 X.2)).2 h1

/-- Two homomorphisms with the same square to one upstairs homomorphism coincide. -/
private theorem eq_of_commutes (hf : ∀ g ∈ J₀, f g ∈ J) (hd : ∀ X ∈ A₀, d X ∈ A)
    (hB : ∀ X ∈ A₀, d X ∈ B ↔ X ∈ B₀) {φK : MoyPrasadHom J A B}
    {φ ψ : MoyPrasadHom J₀ A₀ B₀}
    (hφ : MoyPrasadHom.Commutes f d φ φK) (hψ : MoyPrasadHom.Commutes f d ψ φK) : φ = ψ := by
  refine MonoidHom.ext fun g => ?_
  obtain ⟨X, hX⟩ := exists_ofAdd_mk_eq _ (φ g)
  obtain ⟨Y, hY⟩ := exists_ofAdd_mk_eq _ (ψ g)
  have h1 := hφ g ⟨f g, hf g g.2⟩ rfl X ⟨d X, hd X X.2⟩ rfl hX
  have h2 := hψ g ⟨f g, hf g g.2⟩ rfl Y ⟨d Y, hd Y Y.2⟩ rfl hY
  rw [hX, hY]
  exact congrArg Multiplicative.ofAdd
    (mk_eq_of_mk_map_eq hd hB X Y (Multiplicative.ofAdd.injective (h1.symm.trans h2)))

/-- Surjectivity descends when every extended class is a value on an extended point. -/
private theorem surjective_of_commutes (hf : ∀ g ∈ J₀, f g ∈ J) (hd : ∀ X ∈ A₀, d X ∈ A)
    (hB : ∀ X ∈ A₀, d X ∈ B ↔ X ∈ B₀) {φK : MoyPrasadHom J A B} {φ : MoyPrasadHom J₀ A₀ B₀}
    (hφ : MoyPrasadHom.Commutes f d φ φK)
    (hsurj : ∀ Y : A₀, ∃ g : J₀, φK ⟨f g, hf g g.2⟩ =
      Multiplicative.ofAdd (QuotientAddGroup.mk ⟨d Y, hd Y Y.2⟩)) :
    Function.Surjective φ := by
  intro y
  obtain ⟨Y, rfl⟩ := exists_ofAdd_mk_eq _ y
  obtain ⟨g, hg⟩ := hsurj Y
  refine ⟨g, ?_⟩
  obtain ⟨X, hX⟩ := exists_ofAdd_mk_eq _ (φ g)
  have h1 := hφ g ⟨f g, hf g g.2⟩ rfl X ⟨d X, hd X X.2⟩ rfl hX
  rw [hX]
  exact congrArg Multiplicative.ofAdd
    (mk_eq_of_mk_map_eq hd hB X Y (Multiplicative.ofAdd.injective (h1.symm.trans hg)))

/-- The kernel descends when the depth-`s` group and lattice are reflected. -/
private theorem ker_eq_of_commutes (hf : ∀ g ∈ J₀, f g ∈ J) (hd : ∀ X ∈ A₀, d X ∈ A)
    (hB : ∀ X ∈ A₀, d X ∈ B ↔ X ∈ B₀) (hfs : ∀ g ∈ J₀, f g ∈ J' ↔ g ∈ J₀')
    {φK : MoyPrasadHom J A B} {φ : MoyPrasadHom J₀ A₀ B₀}
    (hφ : MoyPrasadHom.Commutes f d φ φK) (hker : φK.ker = J'.subgroupOf J) :
    φ.ker = J₀'.subgroupOf J₀ := by
  ext g
  obtain ⟨X, hX⟩ := exists_ofAdd_mk_eq _ (φ g)
  have h1 := hφ g ⟨f g, hf g g.2⟩ rfl X ⟨d X, hd X X.2⟩ rfl hX
  have hK : (⟨f g, hf g g.2⟩ : J) ∈ φK.ker ↔ f g ∈ J' := by
    rw [hker, Subgroup.mem_subgroupOf]
  rw [MonoidHom.mem_ker, hX, ofAdd_eq_one, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf, Subgroup.mem_subgroupOf, ← hfs g g.2, ← hK,
    MonoidHom.mem_ker, h1, ofAdd_eq_one, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf]
  exact (hB X X.2).symm

/-- Composition of a square with a square over identity maps. -/
private theorem commutes_trans {Γ₂ M₂ : Type*} [Group Γ₂] [AddCommGroup M₂]
    {J₂ : Subgroup Γ₂} {A₂ B₂ : AddSubgroup M₂} {f' : Γ →* Γ₂} {d' : M →+ M₂}
    {f₂ : Γ₀ →* Γ₂} {d₂ : M₀ →+ M₂}
    (hf : ∀ g ∈ J₀, f g ∈ J) (hd : ∀ X ∈ A₀, d X ∈ A)
    (hf₂ : ∀ g, f₂ g = f' (f g)) (hd₂ : ∀ X, d₂ X = d' (d X))
    {φ : MoyPrasadHom J₀ A₀ B₀} {φ₁ : MoyPrasadHom J A B} {φ₂ : MoyPrasadHom J₂ A₂ B₂}
    (h₁ : MoyPrasadHom.Commutes f d φ φ₁) (h₂ : MoyPrasadHom.Commutes f' d' φ₁ φ₂) :
    MoyPrasadHom.Commutes f₂ d₂ φ φ₂ := by
  intro g g' hg X Y hY hX
  exact h₂ ⟨f g, hf g g.2⟩ g' (hg.trans (hf₂ g)) ⟨d X, hd X X.2⟩ Y (hY.trans (hd₂ X))
    (h₁ g _ rfl X _ rfl hX)

end Descent

namespace ParahoricBuildingData

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment)

local notation "Kᵤ" => inertiaFixedField F
local notation "Oᵤ" => fixedFieldIntegers F
local notation "H" => baseChanged F (UnramifiedClosure F) G

local instance : IsAffineHom (H).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

include hG hP h in
/-- Descent of the specified product homomorphism of a lift: the base homomorphism with
the same square exists, is surjective and has the depth-`s` kernel. -/
theorem exists_baseMoyPrasadHom_compatible
    (htransport : MoyPrasadUnramifiedLiftTransportStatement.{u})
    (hgalois : UnramifiedMoyPrasadProductGaloisStatement.{u})
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift) {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hWeak : IsWeaklyInducedTorus F (L.buildingData.centralizerTorus L.centralizer_isTorus))
    (φK : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s)
    (hφK : L.buildingData.IsMoyPrasadProductHom L.centralizer_isTorus (L.e x) hr hrs hs hWeak φK)
    (hsurj : Function.Surjective φK)
    (hker : φK.ker = (L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) s).subgroupOf
      (L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) r)) :
    ∃ φ : P.BaseMoyPrasadHom hG hP h x r s,
      Function.Surjective φ ∧
      φ.ker = (P.minimalCongruentMoyPrasad h x s).subgroupOf (P.minimalCongruentMoyPrasad h x r) ∧
      P.IsUnramifiedMoyPrasadCompatible hG hP h x L φ φK := by
  have hgal := hgalois F G P t L x r s hr hrs hs
  unfold_aux_proofs at hgal
  let J := L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x)
  let V := L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x)
  let f := rationalExtend F Kᵤ G
  let d := GenericLie.baseChangeMap ↥𝒪[F] Oᵤ Kᵤ G
  have hfJ (v : ℝ≥0) (g : rationalPoints G) (hg : g ∈ P.minimalCongruentMoyPrasad h x v) :
      f g ∈ J v :=
    (P.rationalExtend_mem_moyPrasad_inLift_iff hG hP h x htransport L v g).2 hg
  have hdV (v : ℝ≥0) (X : GenericLie ↥𝒪[F] G) (hX : X ∈ P.moyPrasadLie hG hP h x v) :
      d X ∈ V v :=
    (P.baseChangeMap_mem_moyPrasadDepthLie_inLift_iff hG hP h x htransport L v X).2 hX
  have hB (X : GenericLie ↥𝒪[F] G) (_ : X ∈ (P.moyPrasadLie hG hP h x r).toAddSubgroup) :
      d X ∈ (V s).toAddSubgroup ↔ X ∈ (P.moyPrasadLie hG hP h x s).toAddSubgroup :=
    P.baseChangeMap_mem_moyPrasadDepthLie_inLift_iff hG hP h x htransport L s X
  have hfs (g : rationalPoints G) (_ : g ∈ P.minimalCongruentMoyPrasad h x r) :
      f g ∈ J s ↔ g ∈ P.minimalCongruentMoyPrasad h x s :=
    P.rationalExtend_mem_moyPrasad_inLift_iff hG hP h x htransport L s g
  have hVs : V s ≤ V r := P.moyPrasadDepthLie_inLift_antitone hG hP h x htransport L hrs
  let : LocallyOfFiniteType G.X.hom := by
    let : Smooth G.X.hom := P.isConnectedReductive.smooth
    infer_instance
  -- Values on extended points are classes of extended representatives.
  have hlift (g : P.minimalCongruentMoyPrasad h x r) :
      ∃ Y : (P.moyPrasadLie hG hP h x r).toAddSubgroup, φK ⟨f g, hfJ r g g.2⟩ =
        Multiplicative.ofAdd (QuotientAddGroup.mk ⟨d Y, hdV r Y Y.2⟩) := by
    let gK : J r := ⟨f g, hfJ r g g.2⟩
    obtain ⟨X, hX⟩ := exists_ofAdd_mk_eq _ (φK gK)
    have hconj (σ : Kᵤ ≃ₐ[F] Kᵤ) :
        (genericLieGaloisConjugate G σ X : GenericLie Oᵤ H) - X ∈ V s := by
      obtain ⟨hg', hX', he⟩ := hgal hWeak φK hφK σ gK X hX
      have hfix : (⟨rationalConjugate F Kᵤ G σ gK, hg'⟩ : J r) = gK :=
        Subtype.ext (rationalConjugate_rationalExtend F Kᵤ G σ g)
      rw [hfix, hX] at he
      exact (ofAdd_mk_eq_iff_sub_mem (B := (V s).toAddSubgroup) ⟨_, hX'⟩ X).1 he.symm
    obtain ⟨Y, hY⟩ := exists_baseChange_sub_mem_of_conjugate_sub_mem_unramified G (V s) X hconj
    have hYr : d Y ∈ V r := by
      have h1 := (V r).add_mem (hVs hY) X.2
      rwa [sub_add_cancel] at h1
    refine ⟨⟨Y, (P.baseChangeMap_mem_moyPrasadDepthLie_inLift_iff hG hP h x htransport L r Y).1
      hYr⟩, ?_⟩
    rw [hX]
    apply Eq.symm
    exact (ofAdd_mk_eq_iff_sub_mem (B := (V s).toAddSubgroup) ⟨d Y, hYr⟩ X).2 hY
  -- Every extended class is a value on an extended point.
  have hsurjDesc (Y : (P.moyPrasadLie hG hP h x r).toAddSubgroup) :
      ∃ g : P.minimalCongruentMoyPrasad h x r, φK ⟨f g, hfJ r g g.2⟩ =
        Multiplicative.ofAdd (QuotientAddGroup.mk ⟨d Y, hdV r Y Y.2⟩) := by
    obtain ⟨gK, hgK⟩ := hsurj (Multiplicative.ofAdd (QuotientAddGroup.mk ⟨d Y, hdV r Y Y.2⟩))
    have hcoset (σ : Kᵤ ≃ₐ[F] Kᵤ) :
        (gK : rationalPoints H)⁻¹ * rationalConjugate F Kᵤ G σ gK ∈ J s := by
      obtain ⟨hg', hX', he⟩ := hgal hWeak φK hφK σ gK ⟨d Y, hdV r Y Y.2⟩ hgK
      have he' : φK ⟨_, hg'⟩ = φK gK := by
        rw [he, hgK]
        exact congrArg (fun Z : (V r).toAddSubgroup => Multiplicative.ofAdd
          (QuotientAddGroup.mk Z : _ ⧸ (V s).toAddSubgroup.addSubgroupOf (V r).toAddSubgroup))
          (Subtype.ext (genericLieGaloisConjugate_baseChangeMap G σ Y))
      have hk : gK⁻¹ * ⟨_, hg'⟩ ∈ φK.ker := by
        rw [MonoidHom.mem_ker, φK.map_mul, φK.map_inv, he', inv_mul_cancel]
      rw [hker, Subgroup.mem_subgroupOf] at hk
      exact hk
    let Ms := P.moyPrasadModel hG hP h x s
    have hMs : Ms.baseChangeUnramified.integralPoints = J s :=
      P.moyPrasadModel_unramifiedIntegralPoints_inLift hG hP h x htransport L s
    have hconn : ConnectedSpace
        ((GroupScheme.baseChange (Spec.algebraMap 𝒪[F] 𝓀[F])).obj Ms.group).X.left := by
      change ConnectedSpace Ms.specialFibre.X.left
      exact Ms.hasConnectedSpecialFibre_of_geometricallyConnected
        (Ms.hasGeometricallyConnectedSpecialFibre_of_geometricallyConnected
          (P.moyPrasadModel_hasGeometricallyConnectedFibres hG hP h x s))
    obtain ⟨k, hk, g₀, hg₀⟩ := Ms.hasRationalCosetRepresentatives_baseChangeUnramified
      (P.moyPrasadModel_isSmooth hG hP h x s) hconn gK (by rw [hMs]; exact hcoset)
    have hks : k ∈ J s := hMs ▸ hk
    have hkr : k ∈ J r := BruhatTits.IntegralModels.minimalCongruentMoyPrasad_antitone
      L.buildingData L.centralizer_isTorus (L.e x) hrs hks
    have hg₀r : f g₀ ∈ J r := by
      change rationalExtend F Kᵤ G g₀ ∈ J r
      rw [hg₀]
      exact (J r).mul_mem gK.2 hkr
    have hg₀mem : g₀ ∈ P.minimalCongruentMoyPrasad h x r :=
      (P.rationalExtend_mem_moyPrasad_inLift_iff hG hP h x htransport L r g₀).1 hg₀r
    refine ⟨⟨g₀, hg₀mem⟩, ?_⟩
    have he : (⟨f g₀, hfJ r g₀ hg₀mem⟩ : J r) = gK * ⟨k, hkr⟩ := Subtype.ext hg₀
    have hk1 : φK ⟨k, hkr⟩ = 1 := by
      have hmem : (⟨k, hkr⟩ : J r) ∈ φK.ker := by
        rw [hker, Subgroup.mem_subgroupOf]
        exact hks
      exact hmem
    rw [he, φK.map_mul, hgK, hk1, mul_one]
  obtain ⟨φ, hφ⟩ := exists_commutes_of_lift (fun g hg => hfJ r g hg) (fun X hX => hdV r X hX)
    hB φK hlift
  refine ⟨φ, surjective_of_commutes (fun g hg => hfJ r g hg) (fun X hX => hdV r X hX) hB hφ
      hsurjDesc,
    ker_eq_of_commutes (fun g hg => hfJ r g hg) (fun X hX => hdV r X hX) hB hfs hφ hker, ?_⟩
  unfold_aux_proofs IsUnramifiedMoyPrasadCompatible
  exact ⟨fun v g hg => hfJ v g hg, fun v X hX => hdV v X hX, hφ⟩

include hG hP h in
/-- Compatibility with the specified product homomorphism of the chosen lift gives
compatibility with the specified product homomorphism of any other lift. -/
theorem isUnramifiedMoyPrasadCompatible_of_chosen
    (htransport : MoyPrasadUnramifiedLiftTransportStatement.{u})
    (hequiv : UnramifiedMoyPrasadProductEquivarianceStatement.{u})
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift) {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hWeak₀ : IsWeaklyInducedTorus F (P.unramifiedApartmentLift.2.buildingData.centralizerTorus
      P.unramifiedApartmentLift.2.centralizer_isTorus))
    (φK₀ : P.unramifiedApartmentLift.2.buildingData.UnramifiedMoyPrasadHom
      P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) r s)
    (hφK₀ : P.unramifiedApartmentLift.2.buildingData.IsMoyPrasadProductHom
      P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x)
      hr hrs hs hWeak₀ φK₀)
    (hWeak : IsWeaklyInducedTorus F (L.buildingData.centralizerTorus L.centralizer_isTorus))
    (φK : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s)
    (hφK : L.buildingData.IsMoyPrasadProductHom L.centralizer_isTorus (L.e x) hr hrs hs hWeak φK)
    (φ : P.BaseMoyPrasadHom hG hP h x r s)
    (hφ : P.IsUnramifiedMoyPrasadCompatible hG hP h x P.unramifiedApartmentLift.2 φ φK₀) :
    P.IsUnramifiedMoyPrasadCompatible hG hP h x L φ φK := by
  let L₀ := P.unramifiedApartmentLift.2
  unfold_aux_proofs IsUnramifiedMoyPrasadCompatible at hφ ⊢
  obtain ⟨-, -, hcomm⟩ := hφ
  have hequiv' := hequiv F _ L₀.buildingData L.buildingData L₀.centralizer_isTorus
    L.centralizer_isTorus
  unfold_aux_proofs at hequiv'
  obtain ⟨-, hmap⟩ := hequiv' hWeak₀ hWeak (Iso.refl _) (L₀.e x) (L.e x)
    (P.identityMapsMoyPrasadLift hP x htransport L) r s hr hrs hs φK₀ φK hφK₀ hφK
  refine ⟨fun v g hg => (P.rationalExtend_mem_moyPrasad_inLift_iff hG hP h x htransport L v g).2 hg,
    fun v X hX => (P.baseChangeMap_mem_moyPrasadDepthLie_inLift_iff hG hP h x htransport L v X).2 hX,
    ?_⟩
  refine commutes_trans
    (fun g hg => (P.rationalExtend_mem_moyPrasad_inLift_iff hG hP h x htransport L₀ r g).2 hg)
    (fun X hX => (P.baseChangeMap_mem_moyPrasadDepthLie_inLift_iff hG hP h x htransport L₀ r X).2 hX)
    (fun g => ?_) (fun X => ?_) hcomm hmap
  · simp only [Iso.refl_hom, rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  · simp only [LinearMap.toAddMonoidHom_coe, Iso.refl_hom, GenericLie.map_id]

include hG hP h in
/-- Two base homomorphisms compatible with one homomorphism of a lift coincide. -/
theorem eq_of_isUnramifiedMoyPrasadCompatible
    (htransport : MoyPrasadUnramifiedLiftTransportStatement.{u})
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift) {r s : ℝ≥0}
    (φK : L.buildingData.UnramifiedMoyPrasadHom L.centralizer_isTorus (L.e x) r s)
    (φ ψ : P.BaseMoyPrasadHom hG hP h x r s)
    (hφ : P.IsUnramifiedMoyPrasadCompatible hG hP h x L φ φK)
    (hψ : P.IsUnramifiedMoyPrasadCompatible hG hP h x L ψ φK) : φ = ψ := by
  unfold_aux_proofs IsUnramifiedMoyPrasadCompatible at hφ hψ
  obtain ⟨-, -, hφ⟩ := hφ
  obtain ⟨-, -, hψ⟩ := hψ
  exact eq_of_commutes
    (fun g hg => (P.rationalExtend_mem_moyPrasad_inLift_iff hG hP h x htransport L r g).2 hg)
    (fun X hX => (P.baseChangeMap_mem_moyPrasadDepthLie_inLift_iff hG hP h x htransport L r X).2 hX)
    (fun X _ => P.baseChangeMap_mem_moyPrasadDepthLie_inLift_iff hG hP h x htransport L s X) hφ hψ

private theorem baseMoyPrasadProductExistence_of (hup : UnramifiedMoyPrasadProductExistenceStatement.{u})
    (htransport : MoyPrasadUnramifiedLiftTransportStatement.{u})
    (hequiv : UnramifiedMoyPrasadProductEquivarianceStatement.{u})
    (hgalois : UnramifiedMoyPrasadProductGaloisStatement.{u}) :
    BaseMoyPrasadProductExistenceStatement.{u} := by
  intro F _ _ _ _ G _ P hG hP h x r s hr hrs hs hWeakG
  unfold_aux_proofs
  refine ⟨fun t L v => P.moyPrasadDepthLie_eq_baseChange_inLift hG hP h x htransport L v, ?_⟩
  let L₀ := P.unramifiedApartmentLift.2
  have hW₀ := L₀.buildingData.centralizer_isWeaklyInduced L₀.centralizer_isTorus hWeakG
  have hup₀ := hup F _ L₀.buildingData L₀.centralizer_isTorus (L₀.e x) r s hr hrs hs
  unfold_aux_proofs at hup₀
  obtain ⟨φK₀, hφK₀, hsurj₀, hker₀, -⟩ := hup₀ hW₀
  obtain ⟨φ, hφs, hφk, hφc⟩ := P.exists_baseMoyPrasadHom_compatible hG hP h x htransport hgalois
    L₀ hr hrs hs hW₀ φK₀ hφK₀ hsurj₀ hker₀
  refine ⟨φ, hφs, hφk, fun t L => ?_⟩
  unfold_aux_proofs ParahoricBuildingData.IsMoyPrasadProductHomInLift
  have hW := L.buildingData.centralizer_isWeaklyInduced L.centralizer_isTorus hWeakG
  have hupL := hup F _ L.buildingData L.centralizer_isTorus (L.e x) r s hr hrs hs
  unfold_aux_proofs at hupL
  obtain ⟨φK, hφK, -, -, huniq⟩ := hupL hW
  have hc := P.isUnramifiedMoyPrasadCompatible_of_chosen hG hP h x htransport hequiv L hr hrs hs
    hW₀ φK₀ hφK₀ hW φK hφK φ hφc
  refine ⟨⟨hW, φK, hφK, hc⟩, fun ψ hψ => ?_⟩
  obtain ⟨hW', φK', hφK', hc'⟩ := hψ
  obtain rfl : φK' = φK := huniq φK' hφK'
  exact P.eq_of_isUnramifiedMoyPrasadCompatible hG hP h x htransport L _ ψ φ hc' hc

end ParahoricBuildingData

/-- **Existence and uniqueness of the product Moy–Prasad comparison** (KP Theorem 13.5.1 (1),
alternative (1) of KP §13.5, in the weakly induced case). -/
theorem moyPrasadProductExistence : MoyPrasadProductExistenceStatement.{u} := by
  intro hordered hassembly hgrading hroot
  have hup := unramifiedMoyPrasadProductExistence_of hordered hassembly hgrading hroot
  exact ⟨hup, ParahoricBuildingData.baseMoyPrasadProductExistence_of hup⟩

end Langlands.Geometry.Building
