import Langlands.Covering.KazhdanPatterson.CoveredTwoBlockExchange
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProductInputStatements
import Langlands.LocalField.ValuativeInfinite
import Langlands.Representation.CuspidalSupport.AssociationReduction

/-! # Weyl transport of a two-block metaplectic tensor product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Shahidi
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)

attribute [local instance] trivialCoefficientAction

universe u uF uA

section PowerFactors

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (h : 0 < r) (κ : ∀ s, CentralTwoCocycle (GeneralLinear s F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ) (e : ℕ)
  (σ : CentralTwoCocycle (GeneralLinear (r + r) F) A) (v : σ.Extension)

local notation "B" => (twoBlocks r r h h)
local notation "Ks" => (fun i : Fin 2 => κ (BlockShape.size B i))
local notation "P" => (powerFactorPreimage B e Ks H c)
private abbrev powerBlockType (i : Fin 2) := ↥(P i)

local notation "Q" => (powerBlockType h κ H c e)
local notation "Comparison" => (NormalizedTwoCocycle.MapData (blockLeviCocycle B Ks H c)
  σ (MonoidHom.id A) (BlockShape.leviEmbedding B F))

private def swapPowerBlocks : (∀ i, P i) →* (∀ i, P i) where
  toFun x := twoBlocksFamily (T := fun s =>
    ↥((determinantPowerSubgroup e s F).comap
      (projection ((κ s).pointwiseMul (determinantTwist H c))))) h h (x 1) (x 0)
  map_one' := by funext i; fin_cases i <;> rfl
  map_mul' x y := by funext i; fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem swapPowerBlocks_single_first (x : P 0) :
    swapPowerBlocks h κ H c e (Pi.mulSingle 0 x) = Pi.mulSingle 1 (M := Q) x := by
  funext i
  fin_cases i
  · change (Pi.mulSingle 0 (M := Q) x) 1 = (Pi.mulSingle 1 (M := Q) x) 0
    erw [Pi.mulSingle_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  · change (Pi.mulSingle 0 (M := Q) x) 0 = (Pi.mulSingle 1 (M := Q) x) 1
    erw [Pi.mulSingle_eq_same]

set_option backward.isDefEq.respectTransparency false in
private theorem swapPowerBlocks_single_second (x : P 1) :
    swapPowerBlocks h κ H c e (Pi.mulSingle 1 x) = Pi.mulSingle 0 (M := Q) x := by
  funext i
  fin_cases i
  · change (Pi.mulSingle 1 (M := Q) x) 1 = (Pi.mulSingle 0 (M := Q) x) 0
    erw [Pi.mulSingle_eq_same]
  · change (Pi.mulSingle 1 (M := Q) x) 0 = (Pi.mulSingle 0 (M := Q) x) 1
    erw [Pi.mulSingle_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem coveredLeviTwoBlockConjugation_powerPresentation
    (hv : projection σ v = (blockWeyl r r F)⁻¹)
    (m : Comparison) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)
    (x : ∀ i, P i) :
    let p := (localAmbientPowerPresentation B e Ks H c σ m hexp Nat.zero_lt_two).projection
    coveredLeviTwoBlockConjugation h σ v hv (coveredLeviPowerEquiv B e σ (p x)).val =
      (coveredLeviPowerEquiv B e σ (p (swapPowerBlocks h κ H c e x))).val := by
  let C := (coveredLeviTwoBlockConjugation h σ v hv).toMonoidHom
  let p := (localAmbientPowerPresentation B e Ks H c σ m hexp Nat.zero_lt_two).projection
  let q := (coveredLeviPowerSubgroup B e σ).subtype.comp
    ((coveredLeviPowerEquiv B e σ).toMonoidHom.comp p)
  let s := swapPowerBlocks h κ H c e
  have hq (i : Fin 2) (y : P i) :
      q (Pi.mulSingle i y) = coveredLeviBlockInclusion B σ Ks H c m i y.val :=
    coveredLeviPowerEquiv_projection_mulSingle B σ Ks H c m e hexp Nat.zero_lt_two i y
  have Hq : C.comp q = q.comp s := by
    apply MonoidHom.pi_ext
    intro i y
    change C (q (Pi.mulSingle i y)) = q (s (Pi.mulSingle i y))
    fin_cases i
    · change C (q (Pi.mulSingle 0 y)) = q (s (Pi.mulSingle 0 y))
      have h₀ : s (Pi.mulSingle 0 y) = Pi.mulSingle 1 (M := Q) y :=
        swapPowerBlocks_single_first h κ H c e y
      rw [h₀, hq 0, hq 1]
      exact coveredLeviTwoBlockConjugation_first h σ v κ H c e he hexp hv m y.val y.property
    · change C (q (Pi.mulSingle 1 y)) = q (s (Pi.mulSingle 1 y))
      have h₁ : s (Pi.mulSingle 1 y) = Pi.mulSingle 0 (M := Q) y :=
        swapPowerBlocks_single_second h κ H c e y
      rw [h₁, hq 1, hq 0]
      exact coveredLeviTwoBlockConjugation_second h σ v κ H c e he hexp hv m y.val y.property
  exact DFunLike.congr_fun Hq x

end PowerFactors

section Tensor

variable {V W : Fin 2 → Type u}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  (l₀ : V 0 ≃ₗ[ℂ] W 1) (l₁ : V 1 ≃ₗ[ℂ] W 0)

private def exchangedTensorSlots :
    ∀ i : Fin 2, V (Fin.revPerm.symm i) ≃ₗ[ℂ] W i :=
  Fin.cases l₁ (Fin.cases l₀ finZeroElim)

private def tensorBlockExchange : PiTensorProduct ℂ V ≃ₗ[ℂ] PiTensorProduct ℂ W :=
  (PiTensorProduct.reindex ℂ V Fin.revPerm).trans
    (PiTensorProduct.congr (exchangedTensorSlots l₀ l₁))

private theorem tensorBlockExchange_tprod (x : ∀ i, V i) :
    tensorBlockExchange l₀ l₁ (PiTensorProduct.tprod ℂ x) =
      PiTensorProduct.tprod ℂ (Fin.cons (l₁ (x 1)) (Fin.cons (l₀ (x 0)) finZeroElim)) := by
  rw [tensorBlockExchange, LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
    PiTensorProduct.congr_tprod]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem tensorBlockExchange_action
    {N M : Fin 2 → Type*} [∀ i, Group (N i)] [∀ i, Group (M i)]
    (ρ : ∀ i, Representation ℂ (N i) (V i)) (τ : ∀ i, Representation ℂ (M i) (W i))
    (a : ∀ i, N i) (b : ∀ i, M i)
    (h₀ : ∀ x, l₀ (ρ 0 (a 0) x) = τ 1 (b 1) (l₀ x))
    (h₁ : ∀ x, l₁ (ρ 1 (a 1) x) = τ 0 (b 0) (l₁ x))
    (t : PiTensorProduct ℂ V) :
    tensorBlockExchange l₀ l₁ (FiniteTensor.external ρ a t) =
      FiniteTensor.external τ b (tensorBlockExchange l₀ l₁ t) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod k x =>
    simp only [map_smul]
    rw [FiniteTensor.external_tprod, tensorBlockExchange_tprod, tensorBlockExchange_tprod,
      FiniteTensor.external_tprod]
    apply congrArg (k • ·)
    apply congrArg (PiTensorProduct.tprod ℂ)
    funext i
    fin_cases i
    · exact h₁ (x 1)
    · exact h₀ (x 0)
  | add x y hx hy => simp only [map_add, hx, hy]

end Tensor

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An outside normalizer of the covered two-block Levi exchanges the equal-rank tensor factors. -/
theorem kpTwoBlockWeylConjugate : KPTwoBlockWeylConjugateStatement.{u} := by
  intro F _ _ _ _ n _ _ hn hA H _ c hc ψ _ K G D ε r h π₁ π₂ _ _ B m ω τ hτ g hg hnot
  let σ := G (r + r)
  let ι := leviPreimageCoefficientInclusion B σ
  let DA := D (r + r)
  let : TopologicalSpace σ.Extension := DA.topology
  let w := blockWeyl r r F
  let wLift := sectionMap σ w
  let v := wLift⁻¹
  have hv : projection σ v = w⁻¹ := map_inv (projection σ) wLift
  have hgLin (x : GeneralLinear (r + r) F) (hx : x ∈ B.leviSubgroup F) :
      projection σ g * x * (projection σ g)⁻¹ ∈ B.leviSubgroup F := by
    have hmem := hg (sectionMap σ x) hx
    change projection σ (g * sectionMap σ x * g⁻¹) ∈ B.leviSubgroup F at hmem
    rw [map_mul, map_mul, map_inv] at hmem
    exact hmem
  have hnLin : projection σ g ∉ B.leviSubgroup F := hnot
  let : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset F)
  have ht₀ : t ≠ 0 := fun he => ht (by simp [he])
  have ht₁ : Units.mk0 t ht₀ ≠ 1 := by
    intro he
    have he' : t = 1 := congrArg Units.val he
    exact ht (by simp [he'])
  have hl : g * wLift ∈ leviPreimage B σ := by
    change projection σ (g * wLift) ∈ B.leviSubgroup F
    rw [map_mul]
    exact mul_blockWeyl_mem_levi_of_conj_le h (Units.mk0 t ht₀) ht₁ (projection σ g) hgLin hnLin
  let l : leviPreimage B σ := ⟨g * wLift, hl⟩
  let C := coveredLeviTwoBlockConjugationContinuous h σ v hv DA
  have hC : C.toMonoidHom.comp ι = ι :=
    MonoidHom.ext (coveredLeviTwoBlockConjugation_coefficient h σ v hv)
  let τ' := (GenuineSmoothRep.pullbackFunctor ι ε C ι hC).obj τ
  let T : τ.obj ≃ₗ[ℂ] τ'.obj :=
    LinearMap.GeneralLinearGroup.toLinearEquiv (τ.obj.representation.asGroupHom l⁻¹)
  obtain ⟨hirr, hcenter, f, z, hz⟩ := hτ
  refine ⟨τ', T, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (CuspidalSupport.isIrreducible_comp_mulEquiv_iff τ.obj.representation C.toMulEquiv).mpr hirr
  · intro a x
    let b : leviPreimage B σ := ⟨a.val, center_le_leviPreimage B σ a.property⟩
    have hb : C b = b := by
      apply Subtype.ext
      change v * a.val * v⁻¹ = a.val
      rw [Subgroup.mem_center_iff.mp a.property v, mul_assoc, mul_inv_cancel, mul_one]
    change τ.obj.representation (C b) x = (ω a : ℂ) • x
    rw [hb]
    exact hcenter a x
  · let Ks := fun i : Fin B.length => K (B.size i)
    let Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B Ks H c i)) :=
      fun i => D (B.size i)
    let P := fun i : Fin B.length => powerFactorPreimage B n Ks H c i
    let : ∀ i : Fin B.length, TopologicalSpace (P i) :=
      fun i => powerFactorPreimageTopology B n Ks H c i (Dᵢ i)
    let fam := twoBlocksFamily (T := fun s => letI := (D s).topology;
      GenuineSmoothRep.{u, u, u} (inl (G s)) ε) h h π₁ π₂
    let fam' := twoBlocksFamily (T := fun s => letI := (D s).topology;
      GenuineSmoothRep.{u, u, u} (inl (G s)) ε) h h π₂ π₁
    let R := blockPowerRestriction B n ε Ks H c Dᵢ
    let V := fun i => (R i).obj (fam i)
    let V' := fun i => (R i).obj (fam' i)
    let Y := (coveredLeviPowerTensor B n σ hn DA ε Ks H c m hA Dᵢ Nat.zero_lt_two V).obj
    let Y' := (coveredLeviPowerTensor B n σ hn DA ε Ks H c m hA Dᵢ Nat.zero_lt_two V').obj
    let E : Y' ≃ₗ[ℂ] Y := tensorBlockExchange (V := fun i => (V' i).obj) (W := fun i => (V i).obj)
      (LinearEquiv.refl ℂ _) (LinearEquiv.refl ℂ _)
    let p := localAmbientPowerPresentation B n Ks H c σ m hA Nat.zero_lt_two
    let s := swapPowerBlocks h K H c n
    let q := coveredLeviPowerEquiv B n σ
    let S := coveredLeviPowerRestriction B n σ DA ε
    have hact (a : ∀ i, P i) (x : Y') :
        E (Y'.representation (q (p.projection a)) x) =
          Y.representation (q (p.projection (s a))) (E x) := by
      have hAct₁ := coveredLeviPowerTensor_projection B n σ hn DA ε Ks H c m hA Dᵢ
        Nat.zero_lt_two V' a
      have hAct₂ := coveredLeviPowerTensor_projection B n σ hn DA ε Ks H c m hA Dᵢ
        Nat.zero_lt_two V (s a)
      change Y'.representation (q (p.projection a)) = _ at hAct₁
      change Y.representation (q (p.projection (s a))) = _ at hAct₂
      rw [hAct₁, hAct₂]
      change E (FiniteTensor.external (fun i => (V' i).obj.representation) a x) =
        FiniteTensor.external (fun i => (V i).obj.representation) (s a) (E x)
      exact tensorBlockExchange_action (V := fun i => (V' i).obj) (W := fun i => (V i).obj)
        (N := fun i => P i) (M := fun i => P i)
        (LinearEquiv.refl ℂ ((V' 0).obj : Type u)) (LinearEquiv.refl ℂ ((V' 1).obj : Type u))
        (fun i => (V' i).obj.representation) (fun i => (V i).obj.representation) a (s a)
        (fun _ => rfl) (fun _ => rfl) x
    let f₀ : Y ⟶ (S.obj τ).obj := f
    have hIntertw (a : coveredLeviPowerSubgroup B n σ) (x : Y') :
        SmoothRep.hom f₀ (E (Y'.representation a x)) =
          (S.obj τ').obj.representation a (SmoothRep.hom f₀ (E x)) := by
      have hsurj := q.surjective.comp p.surjective
      obtain ⟨b, rfl⟩ := hsurj a
      change SmoothRep.hom f₀ (E (Y'.representation (q (p.projection b)) x)) =
        τ.obj.representation (C (q (p.projection b)).val) (SmoothRep.hom f₀ (E x))
      have hgroup : C (q (p.projection b)).val = (q (p.projection (s b))).val :=
        coveredLeviTwoBlockConjugation_powerPresentation h K H c n σ v hv m hn hA b
      calc
        _ = SmoothRep.hom f₀ (Y.representation (q (p.projection (s b))) (E x)) :=
          congrArg (fun y : Y => SmoothRep.hom f₀ y) (hact b x)
        _ = τ.obj.representation (q (p.projection (s b))).val (SmoothRep.hom f₀ (E x)) :=
          (SmoothRep.hom f₀).isIntertwining _ _ (q (p.projection (s b))) (E x)
        _ = _ := congrArg (fun a : leviPreimage B σ =>
          τ.obj.representation a (SmoothRep.hom f₀ (E x))) hgroup.symm
    let f' : Y'.representation.IntertwiningMap (S.obj τ').obj.representation :=
      { toLinearMap := (SmoothRep.hom f₀).toLinearMap.comp E.toLinearMap
        isIntertwining' := fun a => LinearMap.ext (hIntertw a) }
    obtain ⟨y, hy⟩ := E.surjective (show Y from z)
    refine ⟨SmoothRep.ofHom f', y, ?_⟩
    change SmoothRep.hom f₀ (E y) ≠ 0
    exact fun he => hz ((congrArg (fun x : Y => SmoothRep.hom f₀ x) hy).symm.trans he)
  · intro x z
    let y : leviPreimage B σ := ⟨g * x.val * g⁻¹, hg x.val x.property⟩
    have he : l⁻¹ * y = C x * l⁻¹ := by
      apply Subtype.ext
      change (g * wLift)⁻¹ * (g * x.val * g⁻¹) = (v * x.val * v⁻¹) * (g * wLift)⁻¹
      dsimp only [v]
      group
    change τ.obj.representation l⁻¹ (τ.obj.representation y z) =
      τ.obj.representation (C x) (τ.obj.representation l⁻¹ z)
    simpa only [map_mul, Module.End.mul_apply] using
      congrArg (fun a : leviPreimage B σ => τ.obj.representation a z) he

end Langlands.KazhdanPatterson
