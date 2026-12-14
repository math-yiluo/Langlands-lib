import Langlands.Representation.Unramified.UnramifiedTwistHecke
import Langlands.Representation.Unramified.SphericalHeckeCoefficient
import Langlands.Representation.TensorProduct.ExternalMultiplicitySeparation

/-! # Spherical convolution on sections with separating Levi coefficients -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace Langlands.Unramified

open MeasureTheory Correspondence GeneralLinear BaseChange Hecke Induction UnramifiedTwistHecke

universe u v w

section Transfer
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]
  {P : Subgroup G} {ρ : Representation ℂ P V} {τ : Representation ℂ P W}

/-- Separation survives smooth induction, by postcomposition at every argument. -/
theorem separating_smoothInduced (h : HasSeparatingIntertwiners ρ τ) :
    HasSeparatingIntertwiners (smoothInduced P ρ) (smoothInduced P τ) := by
  intro f hf
  apply Subtype.ext
  apply Subtype.ext
  funext g
  apply h
  intro q
  exact congrArg (fun y => eval P τ y g) (hf (smoothInducedMap P q))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem self_subquotient (π : Representation ℂ G V) : IsSubquotientOf π π := by
  refine ⟨⊤, ⟨(⊤ : Submodule ℂ V).subtype, fun g => ?_⟩, ?_⟩
  · ext y
    rfl
  · intro y
    exact ⟨⟨y, Submodule.mem_top⟩, rfl⟩

end Transfer

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {r : ℕ}
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
local notation "H" => GeneralLinear (r + 1) F.Carrier
local notation "K" => sphericalOpenSubgroup F r
local notation "μ" => sphericalHaar F r
variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  {W : Type w} [AddCommGroup W] [Module ℂ W]

/-- Apply an algebraic functional after evaluation at a point of the induced section. -/
def inducedValueFunctional {P : Subgroup H} (ρ : Representation ℂ P V) (x : H)
    (L : V →ₗ[ℂ] ℂ) : SmoothFunctions P ρ →ₗ[ℂ] ℂ where
  toFun f := L (eval P ρ f x)
  map_add' _ _ := L.map_add _ _
  map_smul' _ _ := L.map_smul _ _

theorem standard_integral_of_separating {P : Subgroup H} (ρ : Representation ℂ P V)
    (τ : Representation ℂ P W) (hsep : HasSeparatingIntertwiners ρ τ)
    (i : Fin (r + 2)) (c : ℂ)
    (hs : ∀ y : fixedVectors (smoothInduced P τ) (sphericalSubgroup F r),
      (cornerAction μ (smoothInduced P τ) (smoothInduced_smooth P τ) K
        (sphericalOpenSubgroup_isCompact F r) (standardHeckeElement F r i) y : SmoothFunctions P τ) =
        c • y.val)
    (f : H → V) (hf : ∀ (a : P) (g : H), f (a.val * g) = ρ a (f g))
    (hk : ∀ (k : K) (g : H), f (g * k.val) = f g) (x : H) (L : V →ₗ[ℂ] ℂ) :
    (∫ g, standardHeckeElement F r i g * L (f (x * g)) ∂μ) = c * L (f x) := by
  let y := smoothFunctionOf P ρ f hf K hk
  have hy : y ∈ fixedVectors (smoothInduced P ρ) (sphericalSubgroup F r) := by
    intro k
    exact Subtype.ext (Subtype.ext (funext (hk ⟨k.val, k.property⟩)))
  let a := (HeckeAlgebra.Corner.toBiInvariant μ K (sphericalOpenSubgroup_isCompact F r)
    (standardHeckeElement F r i)).val
  have he : integratedAction μ (smoothInduced P ρ) (smoothInduced_smooth P ρ) a y = c • y := by
    apply sub_eq_zero.mp
    apply separating_smoothInduced hsep
    intro T
    have ht : T y ∈ fixedVectors (smoothInduced P τ) (sphericalSubgroup F r) := by
      intro k
      exact (Representation.IntertwiningMap.isIntertwining _ _ T k.val y).symm.trans
        (congrArg T (hy k))
    rw [map_sub, map_smul, integratedAction_intertwiner μ _ (smoothInduced_smooth P τ), sub_eq_zero]
    exact hs ⟨T y, ht⟩
  have he' := congrArg (inducedValueFunctional F ρ x L) he
  rw [integratedAction_dual, map_smul, smul_eq_mul] at he'
  exact he'

open RankinSelberg

section Levi
variable (B : BlockShape (r + 1))

/-- The product of the unramified characters on the Levi blocks. -/
def blockUnramifiedCharacter (z : Fin B.length → ℂˣ) : B.Levi F.Carrier →* ℂˣ where
  toFun m := ∏ j, F.canonicalTopologicalData.determinantUnramifiedCharacter (B.size j) (z j) (m j)
  map_one' := by simp only [Pi.one_apply, map_one, Finset.prod_const_one]
  map_mul' := by intros; simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

/-- Covariance representation with normalized induction and independent unramified twists. -/
def twistedSectionAction (ρ : Representation ℂ (B.Levi F.Carrier) V) (z : Fin B.length → ℂˣ) :=
  twist (F.canonicalTopologicalData.parabolicHalfModulus B)
    ((twist (blockUnramifiedCharacter F B z) ρ).comp (B.leviProjection F.Carrier))

variable {X : Fin B.length → Type w} [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)]
  (τ : ∀ j, Representation ℂ (GeneralLinear (B.size j) F.Carrier) (X j))

private theorem twistedTensor (z : Fin B.length → ℂˣ) (m : B.Levi F.Carrier) :
    B.blockTensor (fun j => twist
      (F.canonicalTopologicalData.determinantUnramifiedCharacter (B.size j) (z j)) (τ j)) m =
      (blockUnramifiedCharacter F B z m : ℂ) • B.blockTensor τ m := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
    LinearMap.smul_apply, BlockShape.blockTensor_tprod, BlockShape.blockTensor_tprod]
  change PiTensorProduct.tprod ℂ (fun j =>
    (F.canonicalTopologicalData.determinantUnramifiedCharacter (B.size j) (z j) (m j) : ℂ) •
      τ j (m j) (x j)) = _
  rw [(PiTensorProduct.tprod ℂ).map_smul_univ, ← Units.coe_prod]
  rfl

theorem separating_twistedSectionAction (ρ : Representation ℂ (B.Levi F.Carrier) V)
    (hsep : HasSeparatingIntertwiners ρ (B.blockTensor τ)) (z : Fin B.length → ℂˣ) :
    HasSeparatingIntertwiners (twistedSectionAction F B ρ z)
      (twist (F.canonicalTopologicalData.parabolicHalfModulus B)
        ((B.blockTensor (fun j => twist
          (F.canonicalTopologicalData.determinantUnramifiedCharacter (B.size j) (z j)) (τ j))).comp
          (B.leviProjection F.Carrier))) := by
  intro x hx
  apply hsep
  intro q
  refine hx ⟨q.toLinearMap, ?_⟩
  intro a
  apply LinearMap.ext
  intro y
  let m := B.leviProjection F.Carrier a
  let c : ℂ := F.canonicalTopologicalData.parabolicHalfModulus B a
  change q (c • ((blockUnramifiedCharacter F B z m : ℂ) • ρ m y)) =
    c • B.blockTensor (fun j => twist
      (F.canonicalTopologicalData.determinantUnramifiedCharacter (B.size j) (z j)) (τ j)) m (q y)
  rw [twistedTensor, LinearMap.smul_apply, map_smul, map_smul,
    Representation.IntertwiningMap.isIntertwining]

end Levi

variable {b : ℕ} (d : Fin b → ℕ) (hd : ∑ j, (d j + 1) = r + 1)
local notation "D" => succBlockShape d hd

/-- A spherical section with a Levi action separated by the chosen local tensor
has the standard Hecke scalar of the union of the twisted block spectra. -/
theorem standard_integral_twistedSection
    (ρ : Representation ℂ ((D).Levi F.Carrier) V)
    (A : ∀ j, AutomorphicObject.{u,w} F (d j).succPNat)
    (s : ∀ j, Eigenvalues (d j + 1)) (hs : ∀ j, HasSphericalSpectrum F (A j) (s j))
    (hsep : HasSeparatingIntertwiners ρ ((D).blockTensor (fun j => (A j).obj.representation)))
    (z : Fin b → ℂˣ) (f : H → V)
    (hf : ∀ (a : (D).parabolic F.Carrier) (g : H), f (a.val * g) =
      twistedSectionAction F D ρ z a (f g))
    (hk : ∀ (k : K) (g : H), f (g * k.val) = f g) (x : H) (L : V →ₗ[ℂ] ℂ) (i : Fin (r + 2)) :
    (∫ g, standardHeckeElement F r i g * L (f (x * g)) ∂μ) =
      standardHeckeScalar F (twistedBlockSpectrum d hd z s) i * L (f x) := by
  refine standard_integral_of_separating F _ _
    (separating_twistedSectionAction F D _ ρ hsep z) i _ ?_ f hf hk x L
  intro y
  exact cornerAction_of_isSubquotientOf_twistedProductInduced_eq_twistedBlockSpectrum F r b d hd A
    s hs z (F.canonicalNormalizedProductInduced D (fun j => twist
      (F.canonicalTopologicalData.determinantUnramifiedCharacter (d j + 1) (z j))
        (A j).obj.representation)) (smoothInduced_smooth _ _) (self_subquotient _) i y

/-- Separation for a Levi with arbitrary trivial multiplicity spaces on the blocks. -/
theorem separating_blockTensor_of_multiplicity
    {X : Fin b → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    {M : Fin b → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (σ : ∀ i, Representation ℂ (GeneralLinear (d i + 1) F.Carrier) (X i))
    (A : ∀ i, AutomorphicObject.{u,w} F (d i).succPNat)
    (e : ∀ i, (σ i).Equiv ((A i).obj.representation.tprod
      (Representation.trivial ℂ (GeneralLinear (d i + 1) F.Carrier) (M i)))) :
    HasSeparatingIntertwiners ((D).blockTensor σ) ((D).blockTensor (fun i => (A i).obj.representation)) :=
  hasSeparatingIntertwiners_external_of_multiplicity e

end Langlands.Unramified
