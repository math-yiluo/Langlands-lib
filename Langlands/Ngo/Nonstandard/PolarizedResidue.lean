import Langlands.Ngo.Nonstandard.ResidueColumns
import Langlands.Ngo.Support.GeometricTatePolarizationProof

/-! # Residue Galois action on a polarized Tate quotient -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry CommGroupScheme AbelianScheme

/-- The map out of the coefficient fibre is onto, with kernel the radical
of a form coming from an alternating coefficient pairing. -/
def IsPolarizedResidueQuotient {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} (x : X)
    {T : Modules ℓ X} {W : Type w} [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    (r : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] W) : Prop :=
  Function.Surjective r ∧ ∃ (b : CondensedQbarPairing ℓ X T)
    (B : LinearMap.BilinForm (PadicAlgCl ℓ) ((fiber ℓ X x).obj T)),
    IsAlternatingCoefficientPairing ℓ X T b ∧ IsGeometricFiberPairing ℓ X T b x B ∧
    LinearMap.ker B = LinearMap.ker r

namespace IsPolarizedResidueQuotient

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {x : X} {T : Modules ℓ X}
    {W : Type w} [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    {r : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] W}

/-- Exactness of the geometric Chevalley sequence converts the affine
radical condition to the kernel condition in fibre coordinates. -/
theorem of_chevalley {k : Type u} [Field k] [IsAlgClosed k] (hk : (ℓ : k) ≠ 0)
    {G : CommGroupScheme (Spec (.of k))} {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)
    (hc : ConnectedSpace G.X.left) {A : AbelianScheme (Spec (.of k))}
    {q : G ⟶ A.toCommGroupScheme} (hq : IsGeometricChevalleyQuotient G A q)
    {b : CondensedQbarPairing ℓ X T} (hb : IsAlternatingCoefficientPairing ℓ X T b)
    {B : LinearMap.BilinForm (PadicAlgCl ℓ) ((fiber ℓ X x).obj T)}
    (hB : IsGeometricFiberPairing ℓ X T b x B)
    (e : G.TateSpace ℓ ≃ₗ[PadicAlgCl ℓ] (fiber ℓ X x).obj T)
    (hp : IsTatePolarizationAt ℓ A q (B.compl₁₂ e.toLinearMap e.toLinearMap)) :
    IsPolarizedResidueQuotient x ((tateSpaceMap ℓ q).comp e.symm.toLinearMap) := by
  obtain ⟨a, ha⟩ := exists_hasRelativeDimension_of_field A
  obtain ⟨-, he, hs, -⟩ := geometricChevalleyTate k ℓ hk G d hd hc A a ha q hq
  refine ⟨hs.comp e.symm.surjective, b, B, hb, hB, ?_⟩
  have hk' := hp.2.trans (LinearMap.exact_iff.mp he).symm
  ext z
  obtain ⟨z, rfl⟩ := e.surjective z
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply,
    LinearEquiv.coe_coe, e.symm_apply_apply]
  conv_rhs => rw [← LinearMap.mem_ker, ← hk', LinearMap.mem_ker]
  constructor
  · intro h
    apply LinearMap.ext
    intro w
    change B (e z) (e w) = 0
    rw [h]
    rfl
  · intro h
    apply LinearMap.ext
    intro w
    obtain ⟨w, rfl⟩ := e.surjective w
    exact DFunLike.congr_fun h w

/-- A change of coordinates on the quotient may also change its universe. -/
theorem map (h : IsPolarizedResidueQuotient x r) {W' : Type*} [AddCommGroup W']
    [Module (PadicAlgCl ℓ) W'] (e : W ≃ₗ[PadicAlgCl ℓ] W') :
    IsPolarizedResidueQuotient x (e.toLinearMap.comp r) := by
  obtain ⟨hr, b, B, hb, hB, hk⟩ := h
  refine ⟨e.surjective.comp hr, b, B, hb, hB, hk.trans ?_⟩
  ext z
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
    EmbeddingLike.map_eq_zero_iff]

variable [TopologicalSpace.NoetherianSpace X]

private lemma stable (h : IsPolarizedResidueQuotient x r) (g : ResidueGalois X x) :
    LinearMap.ker r ≤ LinearMap.ker (r.comp (residueRepresentation x T g)) := by
  obtain ⟨-, b, B, hb, hB, hk⟩ := h
  have iso := ((condensedQbarGalois ℓ).1 X x).2.2 T b hb B _ hB (residueRepresentation_isAction x T)
  intro z hz
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker, ← hk, LinearMap.mem_ker]
  rw [← hk, LinearMap.mem_ker] at hz
  ext w
  obtain ⟨w, rfl⟩ := ((residueRepresentation x T).apply_bijective g).surjective w
  rw [iso, hz]
  rfl

private def action (h : IsPolarizedResidueQuotient x r) (g : ResidueGalois X x) :
    Module.End (PadicAlgCl ℓ) W :=
  r.liftOfSurjective h.1 ⟨_, h.stable g⟩

private lemma action_apply (h : IsPolarizedResidueQuotient x r) (g : ResidueGalois X x)
    (z : (fiber ℓ X x).obj T) : h.action g (r z) = r (residueRepresentation x T g z) :=
  LinearMap.equivOfSurjective_apply h.1 (h.stable g)

/-- Descend by the universal property of the surjective linear map. -/
def rep (h : IsPolarizedResidueQuotient x r) : Representation (PadicAlgCl ℓ) (ResidueGalois X x) W where
  toFun := h.action
  map_one' := by
    ext w
    obtain ⟨z, rfl⟩ := h.1 w
    rw [h.action_apply, map_one, Module.End.one_apply, Module.End.one_apply]
  map_mul' g g' := by
    ext w
    obtain ⟨z, rfl⟩ := h.1 w
    rw [Module.End.mul_apply, h.action_apply, h.action_apply, h.action_apply, map_mul,
      Module.End.mul_apply]

theorem desc (h : IsPolarizedResidueQuotient x r) (g : ResidueGalois X x)
    (z : (fiber ℓ X x).obj T) : r (residueRepresentation x T g z) = h.rep g (r z) :=
  (h.action_apply g z).symm

theorem unique (h : IsPolarizedResidueQuotient x r)
    (τ : Representation (PadicAlgCl ℓ) (ResidueGalois X x) W)
    (ht : ∀ g z, r (residueRepresentation x T g z) = τ g (r z)) : τ = h.rep := by
  apply MonoidHom.ext
  intro g
  ext w
  obtain ⟨z, rfl⟩ := h.1 w
  rw [← ht, h.desc]

theorem rep_map (h : IsPolarizedResidueQuotient x r) {W' : Type*} [AddCommGroup W']
    [Module (PadicAlgCl ℓ) W'] (e : W ≃ₗ[PadicAlgCl ℓ] W')
    (g : ResidueGalois X x) (w : W) : e (h.rep g w) = (h.map e).rep g (e w) := by
  obtain ⟨z, rfl⟩ := h.1 w
  rw [← h.desc]
  exact (h.map e).desc g z

/-- Comparison after restricting to a local Galois group only requires
an intertwiner on the full Tate space, before taking the quotient. -/
theorem desc_comp (h : IsPolarizedResidueQuotient x r) {Γ : Type v} [Group Γ]
    (φ : Γ →* ResidueGalois X x) {M : Type*} [AddCommGroup M] [Module (PadicAlgCl ℓ) M]
    (i : M →ₗ[PadicAlgCl ℓ] (fiber ℓ X x).obj T) {a : Γ → Module.End (PadicAlgCl ℓ) M}
    (hi : ∀ g z, i (a g z) = residueRepresentation x T (φ g) (i z)) (g : Γ) (z : M) :
    (r.comp i) (a g z) = h.rep (φ g) ((r.comp i) z) := by
  rw [LinearMap.comp_apply, hi, h.desc, LinearMap.comp_apply]

end IsPolarizedResidueQuotient
end Langlands.Ngo.Nonstandard
