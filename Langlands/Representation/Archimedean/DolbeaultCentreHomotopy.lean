import Langlands.Representation.Archimedean.DolbeaultKoszulComplex
import Langlands.Representation.Archimedean.HermitianCentreDecomposition
import Langlands.Representation.Archimedean.DolbeaultCentreHomotopyStatement

/-!
# The centre of `U(𝔤)` on the Dolbeault complex

This file proves `DolbeaultCentreHomotopyStatement`. See `DolbeaultCentreHomotopy.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Algebra.EnvelopingRightDerivative DolbeaultKoszul

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uV uE

namespace HermitianGrading

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {P : HarishChandraPair K L} (G : HermitianGrading P)

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ιU" => UniversalEnvelopingAlgebra.ι ℂ

/-! ### The subalgebra `𝔨 ⊕ 𝔭⁺` -/

/-- `𝔮 = 𝔨 ⊕ 𝔭⁺`, a Lie subalgebra of `𝔤` complementary to `𝔭⁻`. -/
def kPlus : LieSubalgebra ℂ L :=
  { P.kAlgebra.toSubmodule ⊔ G.plus with
    lie_mem' := by
      intro x y hx hy
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hy
      have hac : ⁅a, c⁆ ∈ P.kAlgebra.toSubmodule := P.kAlgebra.lie_mem ha hc
      have had : ⁅a, d⁆ ∈ G.plus := G.lie_mem_plus ha hd
      have hbc : ⁅b, c⁆ ∈ G.plus := by
        rw [← lie_skew]
        exact neg_mem (G.lie_mem_plus hc hb)
      rw [add_lie, lie_add, lie_add, G.lie_plus_plus hb hd, add_zero]
      exact add_mem (Submodule.mem_sup.mpr ⟨_, hac, _, had, rfl⟩)
        (Submodule.mem_sup_right hbc) }

theorem mem_kPlus {x : L} : x ∈ G.kPlus ↔ x ∈ P.kAlgebra.toSubmodule ⊔ G.plus :=
  Iff.rfl

theorem mem_kPlus_of_mem_kAlgebra {X : L} (hX : X ∈ P.kAlgebra) : X ∈ G.kPlus :=
  G.mem_kPlus.mpr (Submodule.mem_sup_left hX)

theorem ad_mem_plus (k : K) {X : L} (hX : X ∈ G.plus) : P.ad k X ∈ G.plus := by
  rw [mem_plus_iff] at hX ⊢
  rw [← G.ad_element k, ← P.ad_lie, hX]

theorem ad_mem_kPlus (k : K) {X : L} (hX : X ∈ G.kPlus) : P.ad k X ∈ G.kPlus := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (G.mem_kPlus.mp hX)
  rw [map_add]
  exact G.mem_kPlus.mpr (add_mem (Submodule.mem_sup_left (P.ad_mem_kAlgebra k a ha))
    (Submodule.mem_sup_right (G.ad_mem_plus k hb)))

theorem isCompl_kPlus_minus : IsCompl G.kPlus.toSubmodule G.minus := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (G.mem_kPlus.mp hx)
    rw [← G.projMinus_of_mem_minus hx', map_add, G.projMinus_of_mem_kAlgebra ha,
      G.projMinus_of_mem_plus hb, add_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    rw [← G.projPlus_add_projZero_add_projMinus X]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right (G.projMinus_mem_minus X))
    exact G.mem_kPlus.mpr (add_mem (Submodule.mem_sup_right (G.projPlus_mem_plus X))
      (Submodule.mem_sup_left (G.projZero_mem_kAlgebra X)))

theorem sup_kPlus_minus : G.kPlus.toSubmodule ⊔ G.minus = ⊤ :=
  G.isCompl_kPlus_minus.sup_eq_top

theorem lie_minus_minus' : ∀ y ∈ G.minus, ∀ y' ∈ G.minus, ⁅y, y'⁆ = 0 :=
  fun _ hy _ hy' => G.lie_minus_minus hy hy'

theorem lie_mem_minus' (X : P.kAlgebra) : ∀ y ∈ G.minus, ⁅(X : L), y⁆ ∈ G.minus :=
  fun _ hy => G.lie_mem_minus X.2 hy

theorem lie_mem_kPlus' (X : P.kAlgebra) : ∀ a ∈ G.kPlus, ⁅(X : L), a⁆ ∈ G.kPlus :=
  fun _ ha => G.kPlus.lie_mem (G.mem_kPlus_of_mem_kAlgebra X.2) ha

/-! ### The relations of `𝔨` on the Koszul complex -/

section Koszul

variable {E : Type uE} [AddCommGroup E] [Module ℂ E] (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E)

/-- The diagonal action of `X ∈ 𝔨` on `KC_q = U(𝔤) ⊗ Λ^q 𝔭⁻ ⊗ E`. -/
def kDer (X : P.kAlgebra) (q : ℕ) : Module.End ℂ (KC G.minus E q) :=
  diagDer E (X : L) (G.lie_mem_minus' X) (σ X) q

theorem kDer_tmul (X : P.kAlgebra) (q : ℕ) (x : U) (w : ⋀[ℂ]^q G.minus ⊗[ℂ] E) :
    G.kDer σ X q (x ⊗ₜ w) =
      envAd (X : L) x ⊗ₜ w + x ⊗ₜ derLam E (X : L) (G.lie_mem_minus' X) (σ X) q w :=
  diagDer_tmul E (X : L) (G.lie_mem_minus' X) (σ X) q x w

theorem kDer_lmul (X : P.kAlgebra) (q : ℕ) (y : U) (t : KC G.minus E q) :
    G.kDer σ X q (lmul _ y t) = lmul _ (envAd (X : L) y) t + lmul _ y (G.kDer σ X q t) :=
  diagDer_lmul E (X : L) (G.lie_mem_minus' X) (σ X) q y t

theorem bdry_kDer (X : P.kAlgebra) (q : ℕ) (t : KC G.minus E (q + 1)) :
    bdry G.minus E q (G.kDer σ X (q + 1) t) = G.kDer σ X q (bdry G.minus E q t) :=
  bdry_diagDer E (X : L) (G.lie_mem_minus' X) (σ X) q t

/-- The relation operator `x ⊗ w ↦ x X ⊗ w − x ⊗ X w` of `X ∈ 𝔨`. -/
def relOp (X : P.kAlgebra) (q : ℕ) : Module.End ℂ (KC G.minus E q) :=
  lmul (⋀[ℂ]^q G.minus ⊗[ℂ] E) (ιU (X : L)) - G.kDer σ X q

theorem relOp_tmul (X : P.kAlgebra) (q : ℕ) (x : U) (w : ⋀[ℂ]^q G.minus ⊗[ℂ] E) :
    G.relOp σ X q (x ⊗ₜ w) =
      (x * ιU (X : L)) ⊗ₜ w - x ⊗ₜ derLam E (X : L) (G.lie_mem_minus' X) (σ X) q w := by
  rw [relOp, LinearMap.sub_apply, kDer_tmul, lmul_tmul, envAd_apply, TensorProduct.sub_tmul]
  abel

/-- The `𝔨`-relations in degree `q`: the sum of the images of the relation operators. -/
def kRel (q : ℕ) : Submodule ℂ (KC G.minus E q) :=
  ⨆ X : P.kAlgebra, LinearMap.range (G.relOp σ X q)

theorem relOp_mem_kRel (X : P.kAlgebra) {q : ℕ} (t : KC G.minus E q) :
    G.relOp σ X q t ∈ G.kRel σ q :=
  Submodule.mem_iSup_of_mem X (LinearMap.mem_range_self _ t)

theorem map_mem_kRel {p p' : ℕ} (f : KC G.minus E p →ₗ[ℂ] KC G.minus E p')
    (hf : ∀ (X : P.kAlgebra) (t : KC G.minus E p), f (G.relOp σ X p t) = G.relOp σ X p' (f t))
    {t : KC G.minus E p} (ht : t ∈ G.kRel σ p) : f t ∈ G.kRel σ p' := by
  have h : G.kRel σ p ≤ (G.kRel σ p').comap f := iSup_le fun X => by
    rintro _ ⟨s, rfl⟩
    rw [Submodule.mem_comap, hf]
    exact G.relOp_mem_kRel σ X _
  exact h ht

theorem relOp_lmul (X : P.kAlgebra) (q : ℕ) (y : U) (t : KC G.minus E q) :
    G.relOp σ X q (lmul _ y t) = lmul _ y (G.relOp σ X q t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x w => simp only [lmul_tmul, relOp_tmul, map_sub, mul_assoc]
  | add t t' ht ht' => simp only [map_add, ht, ht']

theorem lmul_mem_kRel {q : ℕ} (y : U) {t : KC G.minus E q} (ht : t ∈ G.kRel σ q) :
    lmul _ y t ∈ G.kRel σ q :=
  G.map_mem_kRel σ (lmul _ y) (fun X t => (G.relOp_lmul σ X q y t).symm) ht

theorem bdry_relOp (X : P.kAlgebra) (q : ℕ) (t : KC G.minus E (q + 1)) :
    bdry G.minus E q (G.relOp σ X (q + 1) t) = G.relOp σ X q (bdry G.minus E q t) := by
  simp only [relOp, LinearMap.sub_apply, map_sub, bdry_lmul, bdry_kDer]

/-- A `U(𝔤)`-linear map with values in the relations on the elements `1 ⊗ w` has all its values
in the relations. -/
theorem mem_kRel_of_one_tmul {p : ℕ} (F : Module.End ℂ (KC G.minus E p))
    (hF : ∀ (y : U) (t : KC G.minus E p), F (lmul _ y t) = lmul _ y (F t))
    (h1 : ∀ w, F (1 ⊗ₜ w) ∈ G.kRel σ p) (t : KC G.minus E p) : F t ∈ G.kRel σ p := by
  induction t using TensorProduct.inductionOn with
  | tmul x w =>
    rw [tmul_eq_lmul_one x w, hF]
    exact G.lmul_mem_kRel σ x (h1 w)
  | add t t' ht ht' =>
    rw [map_add]
    exact add_mem ht ht'

variable (R : RightDerivativeData G.kPlus G.minus)

theorem contr_kDer (X : P.kAlgebra) (q : ℕ) (t : KC G.minus E q) :
    contr E R q (G.kDer σ X q t) = G.kDer σ X (q + 1) (contr E R q t) :=
  contr_diagDer E R (X : L) (G.lie_mem_minus' X) (σ X) G.sup_kPlus_minus (G.lie_mem_kPlus' X) q t

theorem contr_relOp (X : P.kAlgebra) (q : ℕ) (t : KC G.minus E q) :
    contr E R q (G.relOp σ X q t) = G.relOp σ X (q + 1) (contr E R q t) := by
  simp only [relOp, LinearMap.sub_apply, map_sub,
    contr_lmul E R q (G.mem_kPlus_of_mem_kAlgebra X.2), G.contr_kDer σ R]

/-! ### The homotopy on the Koszul complex -/

variable (z : UniversalEnvelopingAlgebra ℂ L) (u : UniversalEnvelopingAlgebra ℂ P.kAlgebra)

/-- `Φ_q : x ⊗ w ↦ x z ⊗ w − x ⊗ (1 ⊗ u_E) w` on `KC_q`. -/
def phi (q : ℕ) : Module.End ℂ (KC G.minus E q) :=
  DolbeaultKoszul.ext (TensorProduct.mk ℂ U (⋀[ℂ]^q G.minus ⊗[ℂ] E) z -
    TensorProduct.mk ℂ U (⋀[ℂ]^q G.minus ⊗[ℂ] E) 1 ∘ₗ
      (UniversalEnvelopingAlgebra.lift ℂ σ u).lTensor (⋀[ℂ]^q G.minus))

theorem phi_tmul (q : ℕ) (x : U) (w : ⋀[ℂ]^q G.minus ⊗[ℂ] E) :
    G.phi σ z u q (x ⊗ₜ w) =
      (x * z) ⊗ₜ w - x ⊗ₜ (UniversalEnvelopingAlgebra.lift ℂ σ u).lTensor _ w := by
  simp only [phi, ext_tmul, LinearMap.sub_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
    map_sub, lmul_tmul, mul_one]

theorem phi_lmul (q : ℕ) (y : U) (t : KC G.minus E q) :
    G.phi σ z u q (lmul _ y t) = lmul _ y (G.phi σ z u q t) :=
  ext_lmul _ y t

/-- The generators of the homotopy, `η_q : Λ^q 𝔭⁻ ⊗ E → KC_{q+1}`: `η_0(w) = κ((z − u) ⊗ w)` and
`η_{q+1}(w) = κ(Φ(1 ⊗ w) − H_q(∂(1 ⊗ w)))`, where `H_q` is the `U(𝔤)`-linear extension of `η_q`. -/
def eta : (q : ℕ) → (⋀[ℂ]^q G.minus ⊗[ℂ] E) →ₗ[ℂ] KC G.minus E (q + 1)
  | 0 => contr E R 0 ∘ₗ
      TensorProduct.mk ℂ U (⋀[ℂ]^0 G.minus ⊗[ℂ] E) (z - P.envelopingKInclusion u)
  | q + 1 => contr E R (q + 1) ∘ₗ
      (G.phi σ z u (q + 1) ∘ₗ TensorProduct.mk ℂ U (⋀[ℂ]^(q + 1) G.minus ⊗[ℂ] E) 1 -
        DolbeaultKoszul.ext (eta q) ∘ₗ bdry G.minus E q ∘ₗ
          TensorProduct.mk ℂ U (⋀[ℂ]^(q + 1) G.minus ⊗[ℂ] E) 1)

/-- The homotopy `H_q : KC_q → KC_{q+1}`, the `U(𝔤)`-linear extension of `η_q`. -/
def homH (q : ℕ) : KC G.minus E q →ₗ[ℂ] KC G.minus E (q + 1) :=
  DolbeaultKoszul.ext (G.eta σ R z u q)

theorem eta_zero (w : ⋀[ℂ]^0 G.minus ⊗[ℂ] E) :
    G.eta σ R z u 0 w = contr E R 0 ((z - P.envelopingKInclusion u) ⊗ₜ w) :=
  rfl

theorem eta_succ (q : ℕ) (w : ⋀[ℂ]^(q + 1) G.minus ⊗[ℂ] E) :
    G.eta σ R z u (q + 1) w = contr E R (q + 1)
      (G.phi σ z u (q + 1) (1 ⊗ₜ w) - G.homH σ R z u q (bdry G.minus E q (1 ⊗ₜ w))) :=
  rfl

theorem homH_one_tmul (q : ℕ) (w : ⋀[ℂ]^q G.minus ⊗[ℂ] E) :
    G.homH σ R z u q (1 ⊗ₜ w) = G.eta σ R z u q w :=
  ext_one_tmul _ w

theorem homH_lmul (q : ℕ) (y : U) (t : KC G.minus E q) :
    G.homH σ R z u q (lmul _ y t) = lmul _ y (G.homH σ R z u q t) :=
  ext_lmul _ y t

/-! #### The homotopy identity modulo the relations -/

theorem derLam_zero (X : L) (hXA : ∀ y ∈ G.minus, ⁅X, y⁆ ∈ G.minus) (f : Module.End ℂ E) :
    derLam E X hXA f 0 = f.lTensor (⋀[ℂ]^0 G.minus) := by
  refine lam_ext (A := G.minus) (M := ⋀[ℂ]^0 G.minus ⊗[ℂ] E) fun Y e => ?_
  rw [derLam_ιMulti, LinearMap.lTensor_tmul, Finset.univ_eq_empty, Finset.sum_empty,
      TensorProduct.zero_tmul, zero_add]

/-- In degree `0`, `x v ⊗ w ≡ x ⊗ v w` modulo the relations, for `v ∈ U(𝔨)`. -/
theorem tmul_sub_mem_kRel_zero (v : UniversalEnvelopingAlgebra ℂ P.kAlgebra) :
    ∀ (x : U) (w : ⋀[ℂ]^0 G.minus ⊗[ℂ] E),
      (x * P.envelopingKInclusion v) ⊗ₜ w -
        x ⊗ₜ (UniversalEnvelopingAlgebra.lift ℂ σ v).lTensor _ w ∈ G.kRel σ 0 := by
  induction v using InfinitesimalCharacter.envInduction with
  | algebraMap c =>
    intro x w
    have h1 : ((algebraMap ℂ (Module.End ℂ E) c).lTensor (⋀[ℂ]^0 G.minus)) w = c • w := by
      rw [Algebra.algebraMap_eq_smul_one, LinearMap.lTensor_smul, LinearMap.smul_apply,
        Module.End.one_eq_id, LinearMap.lTensor_id, LinearMap.id_apply]
    rw [AlgHom.commutes, AlgHom.commutes, h1, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
      mul_one, TensorProduct.smul_tmul, sub_self]
    exact zero_mem _
  | ι X =>
    intro x w
    rw [HarishChandraPair.envelopingKInclusion_ι, UniversalEnvelopingAlgebra.lift_ι_apply,
      ← G.derLam_zero (X : L) (G.lie_mem_minus' X), ← relOp_tmul]
    exact G.relOp_mem_kRel σ X _
  | mul a b ha hb =>
    intro x w
    have e1 := hb (x * P.envelopingKInclusion a) w
    have e2 := ha x ((UniversalEnvelopingAlgebra.lift ℂ σ b).lTensor _ w)
    rw [map_mul, map_mul, ← mul_assoc, LinearMap.lTensor_mul, Module.End.mul_apply]
    have h := add_mem e1 e2
    rwa [sub_add_sub_cancel] at h
  | add a b ha hb =>
    intro x w
    have h := add_mem (ha x w) (hb x w)
    rw [map_add, map_add, mul_add, LinearMap.lTensor_add, LinearMap.add_apply,
      TensorProduct.add_tmul, TensorProduct.tmul_add]
    convert h using 1
    abel

theorem I3_zero (hzu : z - P.envelopingKInclusion u ∈ G.minusLeftIdeal) (t : KC G.minus E 0) :
    bdry G.minus E 0 (G.homH σ R z u 0 t) - G.phi σ z u 0 t ∈ G.kRel σ 0 := by
  refine G.mem_kRel_of_one_tmul σ (bdry G.minus E 0 ∘ₗ G.homH σ R z u 0 - G.phi σ z u 0)
    (fun y t => ?_) (fun w => ?_) t
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, homH_lmul, bdry_lmul, phi_lmul,
      map_sub]
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, homH_one_tmul, eta_zero]
    rw [bdry_contr_zero E R G.sup_kPlus_minus G.lie_minus_minus' hzu, phi_tmul, one_mul]
    have h := G.tmul_sub_mem_kRel_zero σ u 1 w
    rw [one_mul] at h
    convert neg_mem h using 1
    rw [TensorProduct.sub_tmul]
    abel

theorem bdry_phi (hz : z ∈ Subalgebra.center ℂ U) (q : ℕ) (t : KC G.minus E (q + 1)) :
    bdry G.minus E q (G.phi σ z u (q + 1) t) = G.phi σ z u q (bdry G.minus E q t) := by
  have key : bdry G.minus E q ∘ₗ G.phi σ z u (q + 1) = G.phi σ z u q ∘ₗ bdry G.minus E q := by
    refine kc_ext fun x Y e => ?_
    have hxz : ∀ i : Fin (q + 1), x * z * ιU (Y i : L) = x * ιU (Y i : L) * z := fun i => by
      rw [mul_assoc, mul_assoc, Subalgebra.mem_center_iff.mp hz]
    simp only [LinearMap.comp_apply, phi_tmul, LinearMap.lTensor_tmul, map_sub, bdry_tmul_ιMulti,
      map_sum, map_zsmul, smul_sub, Finset.sum_sub_distrib, hxz]
  exact LinearMap.congr_fun key t

theorem I3_step (hz : z ∈ Subalgebra.center ℂ U) (q : ℕ)
    (hq : ∀ t : KC G.minus E (q + 1),
      bdry G.minus E q (G.homH σ R z u q (bdry G.minus E q t)) -
        G.phi σ z u q (bdry G.minus E q t) ∈ G.kRel σ q)
    (t : KC G.minus E (q + 1)) :
    bdry G.minus E (q + 1) (G.homH σ R z u (q + 1) t) + G.homH σ R z u q (bdry G.minus E q t) -
      G.phi σ z u (q + 1) t ∈ G.kRel σ (q + 1) := by
  refine G.mem_kRel_of_one_tmul σ (bdry G.minus E (q + 1) ∘ₗ G.homH σ R z u (q + 1) +
    G.homH σ R z u q ∘ₗ bdry G.minus E q - G.phi σ z u (q + 1)) (fun y t => ?_) (fun w => ?_) t
  · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, homH_lmul,
      bdry_lmul, phi_lmul, map_sub, map_add]
  · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply]
    obtain ⟨r, hr⟩ : ∃ r, r = G.phi σ z u (q + 1) (1 ⊗ₜ w) -
        G.homH σ R z u q (bdry G.minus E q (1 ⊗ₜ w)) := ⟨_, rfl⟩
    have hH : G.homH σ R z u (q + 1) (1 ⊗ₜ w) = contr E R (q + 1) r := by
      rw [homH_one_tmul, eta_succ, hr]
    have hbc : bdry G.minus E (q + 1) (contr E R (q + 1) r) =
        r - contr E R q (bdry G.minus E q r) :=
      eq_sub_of_add_eq (bdry_contr_add_contr_bdry E R G.sup_kPlus_minus G.lie_minus_minus' q r)
    have hbr : bdry G.minus E q r = -(bdry G.minus E q (G.homH σ R z u q
        (bdry G.minus E q (1 ⊗ₜ w))) - G.phi σ z u q (bdry G.minus E q (1 ⊗ₜ w))) := by
      rw [hr, map_sub, G.bdry_phi σ z u hz]
      abel
    have hmem : contr E R q (bdry G.minus E q r) ∈ G.kRel σ (q + 1) := by
      refine G.map_mem_kRel σ (contr E R q) (fun X t => G.contr_relOp σ R X q t) ?_
      rw [hbr]
      exact neg_mem (hq (1 ⊗ₜ w))
    rw [hH, hbc]
    convert neg_mem hmem using 1
    rw [hr]
    abel

/-- **The homotopy identity modulo the relations**, in positive degrees:
`∂ H + H ∂ − Φ` takes values in the `𝔨`-relations. -/
theorem I3_succ (hz : z ∈ Subalgebra.center ℂ U)
    (hzu : z - P.envelopingKInclusion u ∈ G.minusLeftIdeal) (q : ℕ) (t : KC G.minus E (q + 1)) :
    bdry G.minus E (q + 1) (G.homH σ R z u (q + 1) t) + G.homH σ R z u q (bdry G.minus E q t) -
      G.phi σ z u (q + 1) t ∈ G.kRel σ (q + 1) := by
  induction q with
  | zero => exact G.I3_step σ R z u hz 0 (fun t => G.I3_zero σ R z u hzu _) t
  | succ q ih =>
    refine G.I3_step σ R z u hz (q + 1) (fun t => ?_) t
    have h := ih (bdry G.minus E (q + 1) t)
    rwa [bdry_bdry E G.lie_minus_minus' q t, map_zero, add_zero] at h

/-! #### Equivariance of the homotopy under `𝔨` -/

theorem envAd_eq_zero_of_mem_center (X : L) {y : U} (hy : y ∈ Subalgebra.center ℂ U) :
    envAd X y = 0 := by
  rw [envAd_apply, Subalgebra.mem_center_iff.mp hy, sub_self]

theorem envAd_envelopingKInclusion (X : P.kAlgebra) {v : UniversalEnvelopingAlgebra ℂ P.kAlgebra}
    (hv : v ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.kAlgebra)) :
    envAd (X : L) (P.envelopingKInclusion v) = 0 := by
  rw [envAd_apply, ← HarishChandraPair.envelopingKInclusion_ι, ← map_mul, ← map_mul,
    Subalgebra.mem_center_iff.mp hv, sub_self]

theorem lift_mul_comm_of_mem_center (X : P.kAlgebra) {v : UniversalEnvelopingAlgebra ℂ P.kAlgebra}
    (hv : v ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.kAlgebra)) :
    σ X * UniversalEnvelopingAlgebra.lift ℂ σ v = UniversalEnvelopingAlgebra.lift ℂ σ v * σ X := by
  have h := congrArg (UniversalEnvelopingAlgebra.lift ℂ σ)
    (Subalgebra.mem_center_iff.mp hv (UniversalEnvelopingAlgebra.ι ℂ X))
  simpa only [map_mul, UniversalEnvelopingAlgebra.lift_ι_apply] using h

theorem derLam_lTensor_comm (X : L) (hXA : ∀ y ∈ G.minus, ⁅X, y⁆ ∈ G.minus)
    (f g : Module.End ℂ E) (hfg : f * g = g * f) (q : ℕ) (w : ⋀[ℂ]^q G.minus ⊗[ℂ] E) :
    derLam E X hXA f q (g.lTensor (⋀[ℂ]^q G.minus) w) =
      g.lTensor (⋀[ℂ]^q G.minus) (derLam E X hXA f q w) := by
  have key : derLam E X hXA f q ∘ₗ g.lTensor (⋀[ℂ]^q G.minus) =
      g.lTensor (⋀[ℂ]^q G.minus) ∘ₗ derLam E X hXA f q := by
    refine lam_ext (A := G.minus) (M := ⋀[ℂ]^q G.minus ⊗[ℂ] E) fun Y e => ?_
    have h := LinearMap.congr_fun hfg e
    simp only [Module.End.mul_apply] at h
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, derLam_ιMulti, map_add, h]
  exact LinearMap.congr_fun key w

theorem phi_kDer (hz : z ∈ Subalgebra.center ℂ U)
    (hu : u ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.kAlgebra)) (X : P.kAlgebra)
    (q : ℕ) (t : KC G.minus E q) :
    G.phi σ z u q (G.kDer σ X q t) = G.kDer σ X q (G.phi σ z u q t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x w =>
    rw [kDer_tmul, map_add, phi_tmul, phi_tmul, phi_tmul, map_sub, kDer_tmul, kDer_tmul,
      envAd_mul, envAd_eq_zero_of_mem_center _ hz, mul_zero, add_zero,
      G.derLam_lTensor_comm (X : L) (G.lie_mem_minus' X) (σ X) _
        (lift_mul_comm_of_mem_center σ X hu)]
    abel
  | add t t' ht ht' => simp only [map_add, ht, ht']

theorem ext_kDer (X : P.kAlgebra) {p p' : ℕ}
    (θ : (⋀[ℂ]^p G.minus ⊗[ℂ] E) →ₗ[ℂ] KC G.minus E p')
    (hθ : ∀ w, θ (derLam E (X : L) (G.lie_mem_minus' X) (σ X) p w) = G.kDer σ X p' (θ w))
    (t : KC G.minus E p) :
    DolbeaultKoszul.ext θ (G.kDer σ X p t) = G.kDer σ X p' (DolbeaultKoszul.ext θ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x w => rw [kDer_tmul, map_add, ext_tmul, ext_tmul, ext_tmul, hθ, kDer_lmul]
  | add t t' ht ht' => simp only [map_add, ht, ht']

theorem one_tmul_derLam (X : P.kAlgebra) (q : ℕ) (w : ⋀[ℂ]^q G.minus ⊗[ℂ] E) :
    (1 : U) ⊗ₜ derLam E (X : L) (G.lie_mem_minus' X) (σ X) q w = G.kDer σ X q (1 ⊗ₜ w) := by
  rw [kDer_tmul, envAd_apply, mul_one, one_mul, sub_self, TensorProduct.zero_tmul, zero_add]

/-- `η` commutes with the diagonal action of `𝔨`. -/
theorem eta_kDer (hz : z ∈ Subalgebra.center ℂ U)
    (hu : u ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.kAlgebra)) (X : P.kAlgebra)
    (q : ℕ) (w : ⋀[ℂ]^q G.minus ⊗[ℂ] E) :
    G.eta σ R z u q (derLam E (X : L) (G.lie_mem_minus' X) (σ X) q w) =
      G.kDer σ X (q + 1) (G.eta σ R z u q w) := by
  induction q with
  | zero =>
    rw [eta_zero, eta_zero, ← contr_kDer, kDer_tmul, map_sub, envAd_eq_zero_of_mem_center _ hz,
      envAd_envelopingKInclusion X hu, sub_zero, TensorProduct.zero_tmul]
    exact congrArg (contr E R 0) (zero_add _).symm
  | succ q ih =>
    have hH : ∀ t, G.homH σ R z u q (G.kDer σ X q t) = G.kDer σ X (q + 1) (G.homH σ R z u q t) :=
      fun t => G.ext_kDer σ X (G.eta σ R z u q) ih t
    rw [eta_succ, eta_succ, one_tmul_derLam, G.phi_kDer σ z u hz hu, bdry_kDer, hH, ← map_sub,
      contr_kDer]

/-! #### Equivariance of the homotopy under `K` -/

variable (σK : Representation ℂ K E)

theorem adLieHom_mem_minus (k : K) : ∀ y ∈ G.minus, P.adLieHom k y ∈ G.minus :=
  fun _ hy => G.ad_mem_minus k hy

theorem adLieHom_mem_kPlus (k : K) : ∀ a ∈ G.kPlus, P.adLieHom k a ∈ G.kPlus :=
  fun _ ha => G.ad_mem_kPlus k ha

/-- The diagonal action of `k ∈ K` on `KC_q`. -/
def kMap (k : K) (q : ℕ) : Module.End ℂ (KC G.minus E q) :=
  diagMap E (P.adLieHom k) (G.adLieHom_mem_minus k) (σK k) q

/-- The action `Λ^q Ad(k) ⊗ σ(k)` of `k ∈ K` on `Λ^q 𝔭⁻ ⊗ E`. -/
abbrev kLam (k : K) (q : ℕ) : Module.End ℂ (⋀[ℂ]^q G.minus ⊗[ℂ] E) :=
  mapLam E (P.adLieHom k) (G.adLieHom_mem_minus k) (σK k) q

theorem kMap_tmul (k : K) (q : ℕ) (x : U) (w : ⋀[ℂ]^q G.minus ⊗[ℂ] E) :
    G.kMap σK k q (x ⊗ₜ w) = P.envelopingAd k x ⊗ₜ G.kLam σK k q w :=
  rfl

theorem kMap_lmul (k : K) (q : ℕ) (y : U) (t : KC G.minus E q) :
    G.kMap σK k q (lmul (⋀[ℂ]^q G.minus ⊗[ℂ] E) y t) =
      lmul (⋀[ℂ]^q G.minus ⊗[ℂ] E) (P.envelopingAd k y) (G.kMap σK k q t) :=
  diagMap_lmul E (P.adLieHom k) (G.adLieHom_mem_minus k) (σK k) q y t

theorem bdry_kMap (k : K) (q : ℕ) (t : KC G.minus E (q + 1)) :
    bdry G.minus E q (G.kMap σK k (q + 1) t) = G.kMap σK k q (bdry G.minus E q t) :=
  bdry_diagMap E (P.adLieHom k) (G.adLieHom_mem_minus k) (σK k) q t

theorem contr_kMap (k : K) (q : ℕ) (t : KC G.minus E q) :
    contr E R q (G.kMap σK k q t) = G.kMap σK k (q + 1) (contr E R q t) :=
  contr_diagMap E R (P.adLieHom k) (G.adLieHom_mem_minus k) (σK k) G.sup_kPlus_minus
    (G.adLieHom_mem_kPlus k) q t

theorem ext_kMap (k : K) {p p' : ℕ} (θ : (⋀[ℂ]^p G.minus ⊗[ℂ] E) →ₗ[ℂ] KC G.minus E p')
    (hθ : ∀ w, θ (G.kLam σK k p w) = G.kMap σK k p' (θ w)) (t : KC G.minus E p) :
    DolbeaultKoszul.ext θ (G.kMap σK k p t) = G.kMap σK k p' (DolbeaultKoszul.ext θ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x w => rw [kMap_tmul, ext_tmul, ext_tmul, hθ, kMap_lmul]
  | add t t' ht ht' => simp only [map_add, ht, ht']

theorem rep_lift
    (hσ : ∀ (k : K) (X : P.kAlgebra) (e : E), σK k (σ X e) = σ (P.kAdLieHom k X) (σK k e))
    (k : K) (v : UniversalEnvelopingAlgebra ℂ P.kAlgebra) :
    ∀ e, σK k (UniversalEnvelopingAlgebra.lift ℂ σ v e) =
      UniversalEnvelopingAlgebra.lift ℂ σ (P.envelopingAdK k v) (σK k e) := by
  induction v using InfinitesimalCharacter.envInduction with
  | algebraMap c => intro e; simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | ι X =>
    intro e
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, HarishChandraPair.envelopingAdK_ι,
      UniversalEnvelopingAlgebra.lift_ι_apply, hσ]
  | mul a b ha hb => intro e; simp only [map_mul, Module.End.mul_apply, ha, hb]
  | add a b ha hb => intro e; simp only [map_add, LinearMap.add_apply, ha, hb]

theorem kLam_lTensor_comm (k : K) (g : Module.End ℂ E) (hg : σK k * g = g * σK k) (q : ℕ)
    (w : ⋀[ℂ]^q G.minus ⊗[ℂ] E) :
    G.kLam σK k q (g.lTensor (⋀[ℂ]^q G.minus) w) =
      g.lTensor (⋀[ℂ]^q G.minus) (G.kLam σK k q w) := by
  have key : G.kLam σK k q ∘ₗ g.lTensor (⋀[ℂ]^q G.minus) =
      g.lTensor (⋀[ℂ]^q G.minus) ∘ₗ G.kLam σK k q := by
    refine lam_ext (A := G.minus) (M := ⋀[ℂ]^q G.minus ⊗[ℂ] E) fun Y e => ?_
    have h := LinearMap.congr_fun hg e
    simp only [Module.End.mul_apply] at h
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, kLam, mapLam_ιMulti, h]
  exact LinearMap.congr_fun key w

theorem phi_kMap
    (hσ : ∀ (k : K) (X : P.kAlgebra) (e : E), σK k (σ X e) = σ (P.kAdLieHom k X) (σK k e))
    (k : K) (hzK : P.envelopingAd k z = z) (huK : P.envelopingAdK k u = u) (q : ℕ)
    (t : KC G.minus E q) :
    G.phi σ z u q (G.kMap σK k q t) = G.kMap σK k q (G.phi σ z u q t) := by
  have hg : σK k * UniversalEnvelopingAlgebra.lift ℂ σ u =
      UniversalEnvelopingAlgebra.lift ℂ σ u * σK k :=
    LinearMap.ext fun e => by
      rw [Module.End.mul_apply, Module.End.mul_apply, rep_lift σ σK hσ k u e, huK]
  induction t using TensorProduct.inductionOn with
  | tmul x w =>
    rw [kMap_tmul, phi_tmul, phi_tmul, map_sub, kMap_tmul, kMap_tmul, map_mul, hzK,
      G.kLam_lTensor_comm σK k _ hg]
  | add t t' ht ht' => simp only [map_add, ht, ht']

theorem one_tmul_kLam (k : K) (q : ℕ) (w : ⋀[ℂ]^q G.minus ⊗[ℂ] E) :
    (1 : U) ⊗ₜ G.kLam σK k q w = G.kMap σK k q (1 ⊗ₜ w) := by
  rw [kMap_tmul, map_one]

/-- `η` commutes with the diagonal action of `K`. -/
theorem eta_kMap
    (hσ : ∀ (k : K) (X : P.kAlgebra) (e : E), σK k (σ X e) = σ (P.kAdLieHom k X) (σK k e))
    (k : K) (hzK : P.envelopingAd k z = z) (huK : P.envelopingAdK k u = u) (q : ℕ)
    (w : ⋀[ℂ]^q G.minus ⊗[ℂ] E) :
    G.eta σ R z u q (G.kLam σK k q w) = G.kMap σK k (q + 1) (G.eta σ R z u q w) := by
  induction q with
  | zero =>
    rw [eta_zero, eta_zero, ← contr_kMap, kMap_tmul, map_sub, hzK,
      HarishChandraPair.envelopingAd_envelopingKInclusion, huK]
  | succ q ih =>
    have hH : ∀ t, G.homH σ R z u q (G.kMap σK k q t) = G.kMap σK k (q + 1) (G.homH σ R z u q t) :=
      fun t => G.ext_kMap σK k (G.eta σ R z u q) ih t
    rw [eta_succ, eta_succ, one_tmul_kLam, G.phi_kMap σ z u σK hσ k hzK huK, bdry_kMap, hH,
      ← map_sub, contr_kMap]

/-! ### Cochains as maps on the Koszul complex -/

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- The linear map `ĉ : Λ^q 𝔭⁻ ⊗ E → V` of an alternating map `c : (𝔭⁻)^q → Hom(E, V)`. -/
def cHat {q : ℕ} (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) : ⋀[ℂ]^q G.minus ⊗[ℂ] E →ₗ[ℂ] V :=
  TensorProduct.lift (exteriorPower.alternatingMapLinearEquiv c)

theorem cHat_ιMulti {q : ℕ} (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) (Y : Fin q → G.minus)
    (e : E) : G.cHat c (exteriorPower.ιMulti ℂ q Y ⊗ₜ e) = c Y e := by
  rw [cHat, TensorProduct.lift.tmul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

theorem cHat_add {q : ℕ} (c d : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) :
    G.cHat (c + d) = G.cHat c + G.cHat d :=
  lam_ext (A := G.minus) (M := V) fun Y e => by
    rw [LinearMap.add_apply, cHat_ιMulti, cHat_ιMulti, cHat_ιMulti, _root_.add_apply,
      LinearMap.add_apply]

theorem cHat_smul {q : ℕ} (a : ℂ) (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) :
    G.cHat (a • c) = a • G.cHat c :=
  lam_ext (A := G.minus) (M := V) fun Y e => by
    rw [LinearMap.smul_apply, cHat_ιMulti, cHat_ιMulti, _root_.smul_apply,
      LinearMap.smul_apply]

/-- The `U(𝔤)`-linear extension `c̃ : KC_q → V`, `x ⊗ w ↦ x · ĉ(w)`. -/
def cTilde (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) {q : ℕ} (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) :
    KC G.minus E q →ₗ[ℂ] V :=
  TensorProduct.lift ((LinearMap.llcomp ℂ (⋀[ℂ]^q G.minus ⊗[ℂ] E) V V).flip (G.cHat c) ∘ₗ
    (UniversalEnvelopingAlgebra.lift ℂ π).toLinearMap)

theorem cTilde_tmul (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) {q : ℕ}
    (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) (x : U) (w : ⋀[ℂ]^q G.minus ⊗[ℂ] E) :
    G.cTilde π c (x ⊗ₜ w) = UniversalEnvelopingAlgebra.lift ℂ π x (G.cHat c w) :=
  rfl

theorem cTilde_one_tmul (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) {q : ℕ}
    (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) (w : ⋀[ℂ]^q G.minus ⊗[ℂ] E) :
    G.cTilde π c (1 ⊗ₜ w) = G.cHat c w := by
  rw [cTilde_tmul, map_one, Module.End.one_apply]

theorem cTilde_add (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) {q : ℕ}
    (c d : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) :
    G.cTilde π (c + d) = G.cTilde π c + G.cTilde π d :=
  TensorProduct.ext' fun x w => by
    rw [LinearMap.add_apply, cTilde_tmul, cTilde_tmul, cTilde_tmul, cHat_add, LinearMap.add_apply,
      map_add]

theorem cTilde_smul (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) {q : ℕ} (a : ℂ)
    (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) :
    G.cTilde π (a • c) = a • G.cTilde π c :=
  TensorProduct.ext' fun x w => by
    rw [LinearMap.smul_apply, cTilde_tmul, cTilde_tmul, cHat_smul, LinearMap.smul_apply, map_smul]

theorem cTilde_lmul (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) {q : ℕ}
    (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) (y : U) (t : KC G.minus E q) :
    G.cTilde π c (lmul (⋀[ℂ]^q G.minus ⊗[ℂ] E) y t) =
      UniversalEnvelopingAlgebra.lift ℂ π y (G.cTilde π c t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x w => rw [lmul_tmul, cTilde_tmul, cTilde_tmul, map_mul, Module.End.mul_apply]
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- `c̃ ∘ ∂ = (d̄c)~`. -/
theorem cTilde_bdry (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (q : ℕ)
    (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) (t : KC G.minus E (q + 1)) :
    G.cTilde π c (bdry G.minus E q t) = G.cTilde π (G.dolbeaultDifferential π q c) t := by
  have key : G.cTilde π c ∘ₗ bdry G.minus E q = G.cTilde π (G.dolbeaultDifferential π q c) :=
    kc_ext fun x Y e => by
      simp only [LinearMap.comp_apply, bdry_tmul_ιMulti, map_sum, map_zsmul, cTilde_tmul,
        cHat_ιMulti, dolbeaultDifferential_apply, map_mul, Module.End.mul_apply,
        UniversalEnvelopingAlgebra.lift_ι_apply]
  exact LinearMap.congr_fun key t

/-- **The homotopy** `h_V : C^{q+1}(V; E) → C^q(V; E)`, on all alternating maps: `ĥc = c̃ ∘ η_q`. -/
def homotopy (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (q : ℕ) :
    (G.minus [⋀^Fin (q + 1)]→ₗ[ℂ] (E →ₗ[ℂ] V)) →ₗ[ℂ]
      (G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) where
  toFun c := (TensorProduct.curry (G.cTilde π c ∘ₗ G.eta σ R z u q)).compAlternatingMap
    (exteriorPower.ιMulti ℂ q)
  map_add' c d := by
    ext Y e
    simp only [LinearMap.compAlternatingMap_apply, TensorProduct.curry_apply, LinearMap.comp_apply,
      cTilde_add, LinearMap.add_apply, _root_.add_apply]
  map_smul' a c := by
    ext Y e
    simp only [LinearMap.compAlternatingMap_apply, TensorProduct.curry_apply, LinearMap.comp_apply,
      cTilde_smul, LinearMap.smul_apply, _root_.smul_apply, RingHom.id_apply]

theorem homotopy_apply (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (q : ℕ)
    (c : G.minus [⋀^Fin (q + 1)]→ₗ[ℂ] (E →ₗ[ℂ] V)) (Y : Fin q → G.minus) (e : E) :
    G.homotopy σ R z u π q c Y e =
      G.cTilde π c (G.eta σ R z u q (exteriorPower.ιMulti ℂ q Y ⊗ₜ e)) :=
  rfl

theorem cHat_homotopy (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (q : ℕ)
    (c : G.minus [⋀^Fin (q + 1)]→ₗ[ℂ] (E →ₗ[ℂ] V)) :
    G.cHat (G.homotopy σ R z u π q c) = G.cTilde π c ∘ₗ G.eta σ R z u q :=
  lam_ext (A := G.minus) (M := V) fun Y e => by
    rw [cHat_ιMulti, homotopy_apply, LinearMap.comp_apply]

theorem cTilde_homotopy (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (q : ℕ)
    (c : G.minus [⋀^Fin (q + 1)]→ₗ[ℂ] (E →ₗ[ℂ] V)) (t : KC G.minus E q) :
    G.cTilde π (G.homotopy σ R z u π q c) t = G.cTilde π c (G.homH σ R z u q t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x w =>
    rw [cTilde_tmul, cHat_homotopy, LinearMap.comp_apply, ← cTilde_lmul, homH, ext_tmul]
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-! #### Cochains kill the relations -/

theorem adA_eq_minusBracket (X : P.kAlgebra) :
    adA (X : L) (G.lie_mem_minus' X) = G.minusBracket X :=
  LinearMap.ext fun Y => Subtype.ext (by rw [coe_adA_apply, coe_minusBracket_apply])

theorem cHat_derLam {q : ℕ} (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) (X : P.kAlgebra)
    (Y : Fin q → G.minus) (e : E) :
    G.cHat c (derLam E (X : L) (G.lie_mem_minus' X) (σ X) q (exteriorPower.ιMulti ℂ q Y ⊗ₜ e)) =
      argumentDerivation (G.minusBracket X) (fun Y' => c Y' e) Y + c Y (σ X e) := by
  rw [derLam_ιMulti, map_add, TensorProduct.sum_tmul, map_sum, cHat_ιMulti,
    argumentDerivation_apply, adA_eq_minusBracket]
  simp only [cHat_ιMulti]

theorem lift_cHat_eq_cHat_derLam (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) {q : ℕ}
    (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V))
    (hc : ∀ (X : P.kAlgebra) (Y : Fin q → G.minus) (e : E),
      π (X : L) (c Y e) = argumentDerivation (G.minusBracket X) (fun Y' => c Y' e) Y + c Y (σ X e))
    (X : P.kAlgebra) (w : ⋀[ℂ]^q G.minus ⊗[ℂ] E) :
    π (X : L) (G.cHat c w) = G.cHat c (derLam E (X : L) (G.lie_mem_minus' X) (σ X) q w) := by
  have key : π (X : L) ∘ₗ G.cHat c =
      G.cHat c ∘ₗ derLam E (X : L) (G.lie_mem_minus' X) (σ X) q :=
    lam_ext (A := G.minus) (M := V) fun Y e => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, cHat_ιMulti, G.cHat_derLam σ, hc]
  exact LinearMap.congr_fun key w

theorem cTilde_relOp (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) {q : ℕ}
    (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V))
    (hc : ∀ (X : P.kAlgebra) (Y : Fin q → G.minus) (e : E),
      π (X : L) (c Y e) = argumentDerivation (G.minusBracket X) (fun Y' => c Y' e) Y + c Y (σ X e))
    (X : P.kAlgebra) (t : KC G.minus E q) : G.cTilde π c (G.relOp σ X q t) = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul x w =>
    rw [relOp_tmul, map_sub, cTilde_tmul, cTilde_tmul, map_mul, Module.End.mul_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply, G.lift_cHat_eq_cHat_derLam σ π c hc, sub_self]
  | add t t' ht ht' => rw [map_add, map_add, ht, ht', add_zero]

theorem cTilde_kRel (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) {q : ℕ}
    (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V))
    (hc : ∀ (X : P.kAlgebra) (Y : Fin q → G.minus) (e : E),
      π (X : L) (c Y e) = argumentDerivation (G.minusBracket X) (fun Y' => c Y' e) Y + c Y (σ X e))
    {t : KC G.minus E q} (ht : t ∈ G.kRel σ q) : G.cTilde π c t = 0 := by
  have h : G.kRel σ q ≤ LinearMap.ker (G.cTilde π c) := iSup_le fun X => by
    rintro _ ⟨s, rfl⟩
    exact LinearMap.mem_ker.mpr (G.cTilde_relOp σ π c hc X s)
  exact LinearMap.mem_ker.mp (h ht)

theorem cTilde_kDer (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) {q : ℕ}
    (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V))
    (hc : ∀ (X : P.kAlgebra) (Y : Fin q → G.minus) (e : E),
      π (X : L) (c Y e) = argumentDerivation (G.minusBracket X) (fun Y' => c Y' e) Y + c Y (σ X e))
    (X : P.kAlgebra) (t : KC G.minus E q) :
    G.cTilde π c (G.kDer σ X q t) = π (X : L) (G.cTilde π c t) := by
  have h : G.kDer σ X q t = lmul (⋀[ℂ]^q G.minus ⊗[ℂ] E) (ιU (X : L)) t - G.relOp σ X q t := by
    rw [relOp, LinearMap.sub_apply, sub_sub_cancel]
  rw [h, map_sub, cTilde_lmul, G.cTilde_relOp σ π c hc, sub_zero,
    UniversalEnvelopingAlgebra.lift_ι_apply]

/-! #### `K`-equivariance and naturality -/

theorem envelopingAd_ι_apply (k : K) (X : L) : P.envelopingAd k (ιU X) = ιU (P.ad k X) := by
  rw [HarishChandraPair.envelopingAd, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

theorem lift_envelopingAd (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hcov : ∀ (k : K) (X : L) (v : V), ρ k (π X v) = π (P.ad k X) (ρ k v)) (k : K) (x : U) :
    ∀ v, ρ k (UniversalEnvelopingAlgebra.lift ℂ π x v) =
      UniversalEnvelopingAlgebra.lift ℂ π (P.envelopingAd k x) (ρ k v) := by
  induction x using InfinitesimalCharacter.envInduction with
  | algebraMap c => intro v; simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | ι X =>
    intro v
    rw [envelopingAd_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply, hcov]
  | mul a b ha hb => intro v; simp only [map_mul, Module.End.mul_apply, ha, hb]
  | add a b ha hb => intro v; simp only [map_add, LinearMap.add_apply, ha, hb]

theorem cHat_kLam_ιMulti {q : ℕ} (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) (k : K)
    (Y : Fin q → G.minus) (e : E) :
    G.cHat c (G.kLam σK k q (exteriorPower.ιMulti ℂ q Y ⊗ₜ e)) =
      c (fun j => G.minusAd k (Y j)) (σK k e) := by
  rw [kLam, mapLam_ιMulti, cHat_ιMulti]
  rfl

theorem cTilde_kMap (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hcov : ∀ (k : K) (X : L) (v : V), ρ k (π X v) = π (P.ad k X) (ρ k v)) {q : ℕ}
    (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V))
    (hc : ∀ (k : K) (Y : Fin q → G.minus) (e : E),
      c (fun j => G.minusAd k (Y j)) (σK k e) = ρ k (c Y e))
    (k : K) (t : KC G.minus E q) : G.cTilde π c (G.kMap σK k q t) = ρ k (G.cTilde π c t) := by
  have key : G.cHat c ∘ₗ G.kLam σK k q = ρ k ∘ₗ G.cHat c :=
    lam_ext (A := G.minus) (M := V) fun Y e => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, G.cHat_kLam_ιMulti σK, cHat_ιMulti, hc]
  induction t using TensorProduct.inductionOn with
  | tmul x w =>
    rw [kMap_tmul, cTilde_tmul, cTilde_tmul, ← LinearMap.comp_apply (G.cHat c), key,
      LinearMap.comp_apply, lift_envelopingAd ρ π hcov]
  | add t t' ht ht' => simp only [map_add, ht, ht']

theorem lift_comp_natural {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (π' : L →ₗ⁅ℂ⁆ Module.End ℂ V') (φ : V →ₗ[ℂ] V')
    (hφ : ∀ (X : L) (v : V), φ (π X v) = π' X (φ v)) (x : U) :
    ∀ v, φ (UniversalEnvelopingAlgebra.lift ℂ π x v) = UniversalEnvelopingAlgebra.lift ℂ π' x (φ v) := by
  induction x using InfinitesimalCharacter.envInduction with
  | algebraMap c => intro v; simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | ι X => intro v; simp only [UniversalEnvelopingAlgebra.lift_ι_apply, hφ]
  | mul a b ha hb => intro v; simp only [map_mul, Module.End.mul_apply, ha, hb]
  | add a b ha hb => intro v; simp only [map_add, LinearMap.add_apply, ha, hb]

theorem cTilde_comp {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (π' : L →ₗ⁅ℂ⁆ Module.End ℂ V') (φ : V →ₗ[ℂ] V')
    (hφ : ∀ (X : L) (v : V), φ (π X v) = π' X (φ v)) {q : ℕ}
    (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) (t : KC G.minus E q) :
    G.cTilde π' ((LinearMap.llcomp ℂ E V V' φ).compAlternatingMap c) t = φ (G.cTilde π c t) := by
  have key : G.cHat ((LinearMap.llcomp ℂ E V V' φ).compAlternatingMap c) = φ ∘ₗ G.cHat c :=
    lam_ext (A := G.minus) (M := V') fun Y e => by
      rw [cHat_ιMulti, LinearMap.comp_apply, cHat_ιMulti, LinearMap.compAlternatingMap_apply,
        LinearMap.llcomp_apply]
  induction t using TensorProduct.inductionOn with
  | tmul x w =>
    rw [cTilde_tmul, cTilde_tmul, key, LinearMap.comp_apply, lift_comp_natural π π' φ hφ]
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- Naturality of the homotopy in `V`. -/
theorem homotopy_natural {V' : Type uV} [AddCommGroup V'] [Module ℂ V']
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (π' : L →ₗ⁅ℂ⁆ Module.End ℂ V') (φ : V →ₗ[ℂ] V')
    (hφ : ∀ (X : L) (v : V), φ (π X v) = π' X (φ v)) (q : ℕ)
    (c : G.minus [⋀^Fin (q + 1)]→ₗ[ℂ] (E →ₗ[ℂ] V)) :
    G.homotopy σ R z u π' q ((LinearMap.llcomp ℂ E V V' φ).compAlternatingMap c) =
      (LinearMap.llcomp ℂ E V V' φ).compAlternatingMap (G.homotopy σ R z u π q c) := by
  ext Y e
  rw [homotopy_apply, G.cTilde_comp π π' φ hφ, LinearMap.compAlternatingMap_apply,
    LinearMap.llcomp_apply, homotopy_apply]

/-! ### The homotopy identity and the cochain property -/

/-- The homotopy maps cochains to cochains. -/
theorem homotopy_mem
    (hσ : ∀ (k : K) (X : P.kAlgebra) (e : E), σK k (σ X e) = σ (P.kAdLieHom k X) (σK k e))
    (hz : z ∈ Subalgebra.center ℂ U) (hzK : ∀ k : K, P.envelopingAd k z = z)
    (hu : u ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.kAlgebra))
    (huK : ∀ k : K, P.envelopingAdK k u = u) (ρ : Representation ℂ K V)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hcov : ∀ (k : K) (X : L) (v : V), ρ k (π X v) = π (P.ad k X) (ρ k v)) (q : ℕ)
    {c : G.minus [⋀^Fin (q + 1)]→ₗ[ℂ] (E →ₗ[ℂ] V)}
    (hc : c ∈ G.dolbeaultCochains ρ π σK σ (q + 1)) :
    G.homotopy σ R z u π q c ∈ G.dolbeaultCochains ρ π σK σ q := by
  refine ⟨fun X Y e => ?_, fun k Y e => ?_⟩
  · rw [← G.cHat_derLam σ (G.homotopy σ R z u π q c) X Y e, cHat_homotopy, LinearMap.comp_apply,
      G.eta_kDer σ R z u hz hu X, G.cTilde_kDer σ π c hc.1 X, homotopy_apply]
  · rw [← G.cHat_kLam_ιMulti σK (G.homotopy σ R z u π q c) k Y e, cHat_homotopy,
      LinearMap.comp_apply, G.eta_kMap σ R z u σK hσ k (hzK k) (huK k),
      G.cTilde_kMap σK ρ π hcov c hc.2 k, homotopy_apply]

/-- **The homotopy identity** in degree `q + 1`. -/
theorem homotopy_identity_succ (hz : z ∈ Subalgebra.center ℂ U)
    (hzu : z - P.envelopingKInclusion u ∈ G.minusLeftIdeal) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (q : ℕ) (c : G.minus [⋀^Fin (q + 1)]→ₗ[ℂ] (E →ₗ[ℂ] V))
    (hc : ∀ (X : P.kAlgebra) (Y : Fin (q + 1) → G.minus) (e : E),
      π (X : L) (c Y e) = argumentDerivation (G.minusBracket X) (fun Y' => c Y' e) Y + c Y (σ X e))
    (Y : Fin (q + 1) → G.minus) (e : E) :
    G.dolbeaultDifferential π q (G.homotopy σ R z u π q c) Y e +
        G.homotopy σ R z u π (q + 1) (G.dolbeaultDifferential π (q + 1) c) Y e =
      UniversalEnvelopingAlgebra.lift ℂ π z (c Y e) -
        c Y (UniversalEnvelopingAlgebra.lift ℂ σ u e) := by
  obtain ⟨w, hw⟩ : ∃ w, w = exteriorPower.ιMulti ℂ (q + 1) Y ⊗ₜ[ℂ] e := ⟨_, rfl⟩
  have e1 : G.dolbeaultDifferential π q (G.homotopy σ R z u π q c) Y e =
      G.cTilde π c (G.homH σ R z u q (bdry G.minus E q (1 ⊗ₜ w))) := by
    rw [← cTilde_homotopy, cTilde_bdry, cTilde_one_tmul, hw, cHat_ιMulti]
  have e2 : G.homotopy σ R z u π (q + 1) (G.dolbeaultDifferential π (q + 1) c) Y e =
      G.cTilde π c (bdry G.minus E (q + 1) (G.homH σ R z u (q + 1) (1 ⊗ₜ w))) := by
    rw [homotopy_apply, ← hw, ← homH_one_tmul, cTilde_bdry]
  have h3 := G.cTilde_kRel σ π c hc (G.I3_succ σ R z u hz hzu q (1 ⊗ₜ w))
  rw [map_sub, map_add, sub_eq_zero] at h3
  rw [e1, e2, add_comm, h3, phi_tmul, map_sub, cTilde_tmul, one_mul, cTilde_one_tmul, hw,
    LinearMap.lTensor_tmul, cHat_ιMulti, cHat_ιMulti]

/-- **The homotopy identity** in degree `0`. -/
theorem homotopy_identity_zero (hzu : z - P.envelopingKInclusion u ∈ G.minusLeftIdeal)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (c : G.minus [⋀^Fin 0]→ₗ[ℂ] (E →ₗ[ℂ] V))
    (hc : ∀ (X : P.kAlgebra) (Y : Fin 0 → G.minus) (e : E),
      π (X : L) (c Y e) = argumentDerivation (G.minusBracket X) (fun Y' => c Y' e) Y + c Y (σ X e))
    (Y : Fin 0 → G.minus) (e : E) :
    G.homotopy σ R z u π 0 (G.dolbeaultDifferential π 0 c) Y e =
      UniversalEnvelopingAlgebra.lift ℂ π z (c Y e) -
        c Y (UniversalEnvelopingAlgebra.lift ℂ σ u e) := by
  obtain ⟨w, hw⟩ : ∃ w, w = exteriorPower.ιMulti ℂ 0 Y ⊗ₜ[ℂ] e := ⟨_, rfl⟩
  rw [homotopy_apply, ← hw, ← homH_one_tmul, ← cTilde_bdry]
  have h3 := G.cTilde_kRel σ π c hc (G.I3_zero σ R z u hzu (1 ⊗ₜ w))
  rw [map_sub, sub_eq_zero] at h3
  rw [h3, phi_tmul, map_sub, cTilde_tmul, one_mul, cTilde_one_tmul, hw,
    LinearMap.lTensor_tmul, cHat_ιMulti, cHat_ιMulti]

end Koszul

end HermitianGrading

/-- **The centre of `U(𝔤)` on the Dolbeault complex**: `DolbeaultCentreHomotopyStatement`. -/
theorem dolbeaultCentreHomotopy : DolbeaultCentreHomotopyStatement.{uK, uL, uV, uE} := by
  intro K _ L _ _ _ P G E _ _ σK σ hσ z u hz hzK hzu
  obtain ⟨R⟩ := exists_rightDerivativeData G.kPlus G.minus G.isCompl_kPlus_minus
    G.lie_minus_minus'
  refine ⟨fun V _ _ _ π q => G.homotopy σ R z u π q, ?_, ?_⟩
  · intro V V' _ _ _ _ ρ π ρ' π' φ _ _ hφ _ q c _
    exact G.homotopy_natural σ R z u π π' φ hφ q c
  · intro V _ _ ρ π hcov
    exact ⟨fun q c hc => G.homotopy_mem σ R z u σK hσ hz hzK hzu.1 hzu.2.1 ρ π hcov q hc,
      fun q c hc Y e => G.homotopy_identity_succ σ R z u hz hzu.2.2 π q c hc.1 Y e,
      fun c hc Y e => G.homotopy_identity_zero σ R z u hzu.2.2 π c hc.1 Y e⟩

end Langlands.Archimedean
