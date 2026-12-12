import Langlands.Algebra.EnvelopingRightDerivative
import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthReductionProof
import Langlands.Representation.RealReductive.LanglandsClassification.QuotientByLargestProperSubmodule

/-! # Irreducible quotients and nilradical quotients of finitely generated modules -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace GKModule

/-- Induction over `U(L)` from the unit, linear combinations and left multiplication by
generators. -/
private theorem envelopingInduction {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {C : UniversalEnvelopingAlgebra ℂ L → Prop} (zero : C 0)
    (add : ∀ x y, C x → C y → C (x + y)) (smul : ∀ (c : ℂ) x, C x → C (c • x)) (one : C 1)
    (left : ∀ a x, C x → C (UniversalEnvelopingAlgebra.ι ℂ a * x))
    (x : UniversalEnvelopingAlgebra ℂ L) : C x := by
  have hQA : (⊤ : LieSubalgebra ℂ L).toSubmodule ⊔ (⊥ : Submodule ℂ L) = ⊤ := by simp
  refine Langlands.Algebra.EnvelopingRightDerivative.induction_on hQA zero add smul one
    (fun a _ x hx => left a x hx) (fun y hy x _ => ?_) x
  rw [(Submodule.mem_bot ℂ).mp hy, map_zero, mul_zero]
  exact zero

/-- A subspace stable under the Lie action is stable under the action of `U(𝔤_ℂ)`. -/
theorem lift_apply_mem_of_lieStable (X : GKModule.{u, v, w} R) (W : Submodule ℂ X.Space)
    (hW : ∀ (Z : R.complexLieAlgebra), ∀ x ∈ W, X.lieAction Z x ∈ W)
    (a : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) {x : X.Space} (hx : x ∈ W) :
    UniversalEnvelopingAlgebra.lift ℂ X.lieAction a x ∈ W := by
  induction a using envelopingInduction generalizing x with
  | zero => simp
  | add a b ha hb => simpa using W.add_mem (ha hx) (hb hx)
  | smul c a ha => simpa using W.smul_mem c (ha hx)
  | one => simpa using hx
  | left Z a ha =>
    rw [map_mul, UniversalEnvelopingAlgebra.lift_ι_apply, Module.End.mul_apply]
    exact hW Z _ (ha hx)

/-- A nonzero finitely generated module has a maximal proper stable subspace, since
`U(𝔤_ℂ)` is Noetherian. -/
theorem exists_maximal_stable (X : GKModule.{u, v, w} R) (hX : X.IsFinitelyGenerated)
    [Nontrivial X.Space] :
    ∃ W : GKStableSubspaces X.compactAction X.lieAction, W < ⊤ ∧
      ∀ U : GKStableSubspaces X.compactAction X.lieAction, W ≤ U → U < ⊤ → U = W := by
  let 𝔘 := UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
  let _ : Module 𝔘 X.Space :=
    Module.compHom X.Space (UniversalEnvelopingAlgebra.lift ℂ X.lieAction).toRingHom
  have : IsNoetherianRing 𝔘 :=
    Langlands.Algebra.UniversalEnveloping.envelopingNoetherian ℂ R.complexLieAlgebra
  have hfin : Module.Finite 𝔘 X.Space := hX
  have : IsNoetherian 𝔘 X.Space := isNoetherian_of_isNoetherianRing_of_finite 𝔘 X.Space
  let φ : GKStableSubspaces X.compactAction X.lieAction → Submodule 𝔘 X.Space := fun W =>
    { carrier := W.val
      add_mem' := W.val.add_mem
      zero_mem' := W.val.zero_mem
      smul_mem' := fun a x hx => lift_apply_mem_of_lieStable X W.val W.prop.2 a hx }
  obtain ⟨N, hN, hmax⟩ := set_has_maximal_iff_noetherian.mpr ‹IsNoetherian 𝔘 X.Space›
    {N | ∃ W : GKStableSubspaces X.compactAction X.lieAction, W < ⊤ ∧ φ W = N}
    ⟨φ ⊥, ⊥, lt_top_iff_ne_top.mpr fun h => bot_ne_top (congrArg Subtype.val h), rfl⟩
  obtain ⟨W, hW, rfl⟩ := hN
  refine ⟨W, hW, fun U hWU hU => ?_⟩
  by_contra hne
  refine hmax (φ U) ⟨U, hU, rfl⟩ (lt_of_le_of_ne (show W.val ≤ U.val from hWU) fun h => hne ?_)
  exact Subtype.ext (SetLike.coe_injective (congrArg (fun N : Submodule 𝔘 X.Space =>
    (N : Set X.Space)) h).symm)

/-- The quotient by a maximal proper stable subspace is irreducible. -/
theorem isIrreducible_quotient_of_maximal (X : GKModule.{u, v, w} R)
    (W : GKStableSubspaces X.compactAction X.lieAction) (hW : W < ⊤)
    (hmax : ∀ U : GKStableSubspaces X.compactAction X.lieAction, W ≤ U → U < ⊤ → U = W) :
    (X.quotient W).IsIrreducible := by
  let q : X.Space →ₗ[ℂ] (X.quotient W).Space := W.val.mkQ
  have hq := X.isIntertwiner_mkQ W
  have hsurj : Function.Surjective q := W.val.mkQ_surjective
  have hker : LinearMap.ker q = W.val := Submodule.ker_mkQ W.val
  refine ⟨?_, fun V hVK hVL => ?_⟩
  · have hproper : W.val ≠ ⊤ := fun heq => hW.ne (Subtype.ext heq)
    obtain ⟨x, hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hproper)
    have hqx : q x ≠ 0 := fun h => hx.2 (hker ▸ LinearMap.mem_ker.mpr h)
    exact ⟨⟨q x, 0, hqx⟩⟩
  · let U : GKStableSubspaces X.compactAction X.lieAction :=
      ⟨V.comap q, ⟨fun k x hx => by
        change q (X.compactAction k x) ∈ V
        rw [hq.1]
        exact hVK k (q x) hx, fun Z x hx => by
        change q (X.lieAction Z x) ∈ V
        rw [hq.2]
        exact hVL Z (q x) hx⟩⟩
    have hWU : W ≤ U := fun x hx => by
      change q x ∈ V
      rw [LinearMap.mem_ker.mp (hker.symm ▸ hx : x ∈ LinearMap.ker q)]
      exact V.zero_mem
    by_cases hU : U = ⊤
    · right
      apply eq_top_iff.mpr
      intro y _
      obtain ⟨x, rfl⟩ := hsurj y
      change x ∈ U.val
      rw [hU]
      exact Submodule.mem_top
    · left
      apply eq_bot_iff.mpr
      intro y hy
      obtain ⟨x, rfl⟩ := hsurj y
      have hx : x ∈ U.val := hy
      have hxW : x ∈ W.val := (hmax U hWU (lt_top_iff_ne_top.mpr hU)) ▸ hx
      rw [Submodule.mem_bot]
      exact LinearMap.mem_ker.mp (hker.symm ▸ hxW)

/-- A nonzero finitely generated module has an irreducible quotient. -/
theorem exists_irreducible_quotient (X : GKModule.{u, v, w} R) (hX : X.IsFinitelyGenerated)
    [Nontrivial X.Space] :
    ∃ (Q : GKModule.{u, v, w} R) (q : X.Space →ₗ[ℂ] Q.Space),
      Q.IsIrreducible ∧ X.IsIntertwiner Q q ∧ Function.Surjective q := by
  obtain ⟨W, hW, hmax⟩ := X.exists_maximal_stable hX
  exact ⟨X.quotient W, W.val.mkQ, X.isIrreducible_quotient_of_maximal W hW hmax,
    X.isIntertwiner_mkQ W, W.val.mkQ_surjective⟩

/-- A surjection commuting with the Lie actions carries `𝔫_ℂ X = X` to `𝔫_ℂ Y = Y`. -/
theorem nilradicalPower_one_eq_top_of_surjective (P : ParabolicPair R)
    {X : GKModule.{u, v, w} R} {Y : GKModule.{u, v, w'} R} (f : X.Space →ₗ[ℂ] Y.Space)
    (hf : ∀ (Z : R.complexLieAlgebra) (x : X.Space), f (X.lieAction Z x) = Y.lieAction Z (f x))
    (hs : Function.Surjective f) (hX : X.nilradicalPower P 1 = ⊤) :
    Y.nilradicalPower P 1 = ⊤ := by
  have h := map_nilradicalPower_le P f hf 1
  rw [hX, Submodule.map_top, LinearMap.range_eq_top.mpr hs] at h
  exact top_le_iff.mp h

/-- Finite generation over `U(𝔫_ℂ)` makes `X ⧸ 𝔫_ℂ X` finite-dimensional: the images of
finitely many generators span it. -/
theorem finiteDimensional_quotient_nilradicalPower_one (P : ParabolicPair R)
    (X : GKModule.{u, v, w} R) (hX : X.IsNilradicalFinitelyGenerated P) :
    FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1) := by
  classical
  let 𝔘 := UniversalEnvelopingAlgebra ℂ P.complexNilradical
  let F := UniversalEnvelopingAlgebra.lift ℂ (X.lieAction.comp P.complexNilradical.incl)
  let _ : Module 𝔘 X.Space := Module.compHom X.Space F.toRingHom
  have hfin : Module.Finite 𝔘 X.Space := hX
  obtain ⟨s, hs⟩ := hfin.fg_top
  let N := X.nilradicalPower P 1
  have hmemN (Y : P.complexNilradical) (z : X.Space) : X.lieAction Y z ∈ N :=
    Submodule.subset_span ⟨Y, Y.2, z, Submodule.mem_top, rfl⟩
  have hgen (a : 𝔘) (x : X.Space) : F a x ∈ Submodule.span ℂ {x} ⊔ N := by
    induction a using envelopingInduction with
    | zero => simp
    | add a b ha hb => simpa using Submodule.add_mem _ ha hb
    | smul c a ha => simpa using Submodule.smul_mem _ c ha
    | one => simpa using Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)
    | left Y a _ =>
      rw [map_mul, UniversalEnvelopingAlgebra.lift_ι_apply, Module.End.mul_apply]
      exact Submodule.mem_sup_right (hmemN Y _)
  have hspan : Submodule.span ℂ (N.mkQ '' (s : Set X.Space)) = ⊤ := by
    refine eq_top_iff.mpr fun y hy => ?_
    clear hy
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    have hx : x ∈ Submodule.span 𝔘 (s : Set X.Space) := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem z hz =>
      exact Submodule.subset_span ⟨z, hz, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => simpa using Submodule.add_mem _ ha hb
    | smul a z _ hz =>
      change N.mkQ (F a z) ∈ _
      obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := Submodule.mem_sup.mp (hgen a z)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
      rw [← hy, map_add, map_smul, Submodule.mkQ_apply N y₂,
        (Submodule.Quotient.mk_eq_zero N).mpr hy₂, add_zero]
      exact Submodule.smul_mem _ c hz
  exact ⟨⟨s.image N.mkQ, by rw [Finset.coe_image]; exact hspan⟩⟩

end GKModule

end Langlands.RealReductive
