import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentFlat
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanTests

/-! # Compact-finite tests on full orthogonal induction -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive Langlands.Archimedean

universe u v b d i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {R : RealReductiveGroup 𝔸 H} {G : Type*} [Group G] [TopologicalSpace G]
  {c : Component H G} {P Q S : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν x : P.ComplexDual}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup} {μ y : Q.ComplexDual}
  {D : Option (σ.Space →L[ℂ] σ.Space)} {D' : Option (τ.Space →L[ℂ] τ.Space)}

/-- A linear map acting by a fixed operator on values and reflection on the
argument takes compact-finite vectors to compact-finite vectors. -/
theorem kFinite_pull (hk : ∀ k ∈ R.maximalCompact, c.τ k ∈ R.maximalCompact)
    (T : P.normalizedInductionSmooth σ x →ₗ[ℂ] Q.normalizedInductionSmooth τ y)
    (a : σ.Space → τ.Space) (ht : ∀ f g, (T f).val g = a (f.val (c.τ g)))
    {f : P.normalizedInductionSmooth σ x} (hf : f ∈ kFiniteVectors (Ind P σ x) R.maximalCompact) :
    T f ∈ kFiniteVectors (Ind Q τ y) R.maximalCompact := by
  have := (mem_kFiniteVectors_iff _ _ _).mp hf
  refine (mem_kFiniteVectors_iff _ _ _).mpr ?_
  have h (k : H) : Ind Q τ y k (T f) = T (Ind P σ x (c.τ k) f) := by
    apply Subtype.ext
    funext g
    change (T f).val (k⁻¹ * g) = _
    rw [ht, ht, map_mul, map_inv]
    rfl
  have he : Set.range (fun k : R.maximalCompact => Ind Q τ y k (T f)) =
      T '' Set.range (fun k : R.maximalCompact => Ind P σ x k f) := by
    ext v
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨_, ⟨⟨c.τ k, hk _ k.property⟩, rfl⟩, (h k).symm⟩
    · rintro ⟨_,⟨k,rfl⟩,rfl⟩
      refine ⟨⟨c.τ k, hk _ k.property⟩, ?_⟩
      exact (h (c.τ k)).trans (by rw [twist_twice])
  rw [he, Submodule.span_image]
  infer_instance

/-- Test each chart on inputs compact-finite in both restrictions. -/
def BothTested {E : Type i} (c : Component H G)
    (A : E → c.induced P σ x D →ₗ[ℂ] c.induced Q τ y D') (C : (E → ℂ) → Prop) : Prop :=
  ∀ F, (∀ b, c.res _ D b F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact) →
    ∀ b, ∀ L : Q.normalizedInductionSpace τ y →L[ℂ] ℂ,
      C (fun t => L (Q.normalizedInductionEmbed τ y (c.res _ D' b (A t F))))

variable {E : Type i} {p : E → P.ComplexDual} {q : E → Q.ComplexDual}
  {C : (E → ℂ) → Prop} (hx : c.FlatAt σ D x) (hp : ∀ t, c.FlatAt σ D (p t))
  (hy : c.FlatAt τ D' y) (hq : ∀ t, c.FlatAt τ D' (q t))

theorem tested_lift {T : ∀ t, (Ind P σ (p t)).IntertwiningMap (Ind Q τ (q t))}
    (h : ∀ t, c.Compatible D D' (T t).toLinearMap) (ht : Tested x y T C) :
    c.BothTested (fun t => picture hx (hp t) hy (hq t) (lift (T t) (h t))) C := by
  intro F hF b L
  simp only [res_picture_lift]
  exact ht _ (hF b) L

theorem tested_liftOuter [IsTopologicalGroup G] (e : c.Outer P S)
    {T : ∀ t, (Ind S (e.act σ) (e.parameter (p t))).IntertwiningMap (Ind Q τ (q t))}
    (h : ∀ t, c.Compatible D D' (T t).toLinearMap) (ht : Tested (e.parameter x) y T C) :
    c.BothTested (fun t => picture hx (hp t) hy (hq t) (liftOuter e (T t) (h t))) C := by
  intro F hF b L
  simp only [res_picture_liftOuter]
  exact ht _ (kFinite_pull e.compact (e.translateByτ σ x) id (fun _ _ => rfl) (hF (!b))) L

/-- A scalar identity, including one with cleared normalization factors, lifts at each point. -/
theorem lift_scalar {J N : (Ind P σ ν).IntertwiningMap (Ind Q τ μ)}
    (hJ : c.Compatible D D' J.toLinearMap) (hN : c.Compatible D D' N.toLinearMap)
    {r s : ℂ} (he : r • J = s • N) : r • lift J hJ = s • lift N hN := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  apply c.ext
  intro b
  change c.res _ D' b (r • lift J hJ F) = c.res _ D' b (s • lift N hN F)
  rw [map_smul, map_smul, res_lift, res_lift]
  exact DFunLike.congr_fun he (c.res _ D b F)

theorem liftOuter_scalar [IsTopologicalGroup G] (e : c.Outer P S)
    {J N : (Ind S (e.act σ) (e.parameter ν)).IntertwiningMap (Ind Q τ μ)}
    (hJ : c.Compatible D D' J.toLinearMap) (hN : c.Compatible D D' N.toLinearMap)
    {r s : ℂ} (he : r • J = s • N) : r • liftOuter e J hJ = s • liftOuter e N hN := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  exact DFunLike.congr_fun (lift_scalar hJ hN he) (e.left σ ν D F)

variable {J N : ∀ t, (Ind P σ (p t)).IntertwiningMap (Ind Q τ (q t))}
  {l : Filter E} {r : E → ℂ}

/-- Transfer the normalization equation on its original filter, without
requiring a value of the normalizer at a singular parameter. -/
theorem lift_normalization (hJ : ∀ t, c.Compatible D D' (J t).toLinearMap)
    (hN : ∀ t, c.Compatible D D' (N t).toLinearMap)
    (he : ∀ᶠ t in l, ∀ f, J t f = r t • N t f) :
    ∀ᶠ t in l, ∀ F, lift (J t) (hJ t) F = r t • lift (N t) (hN t) F := by
  filter_upwards [he] with t ht F
  apply c.ext
  intro b
  rw [map_smul, res_lift, res_lift, ht]

theorem liftOuter_normalization [IsTopologicalGroup G] (e : c.Outer P S)
    {J N : ∀ t, (Ind S (e.act σ) (e.parameter (p t))).IntertwiningMap (Ind Q τ (q t))}
    (hJ : ∀ t, c.Compatible D D' (J t).toLinearMap)
    (hN : ∀ t, c.Compatible D D' (N t).toLinearMap)
    (he : ∀ᶠ t in l, ∀ f, J t f = r t • N t f) :
    ∀ᶠ t in l, ∀ F, liftOuter e (J t) (hJ t) F = r t • liftOuter e (N t) (hN t) F := by
  filter_upwards [lift_normalization hJ hN he] with t ht F
  exact ht (e.left σ (p t) D F)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
