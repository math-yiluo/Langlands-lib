import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallPrincipalGraph
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanModels
import Langlands.Representation.RealReductive.InductionContinuousVectors

/-! # Lifting compact-finite sections through closed graphs -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.PrincipalGraph

open Langlands.RealReductive Langlands.Archimedean _root_.MeasureTheory

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

section
variable {π : HilbertRepresentation.{v,b} G} {τ : HilbertRepresentation.{v,d} G}
  (a : PrincipalGraph R π τ)

theorem unique {x y z} (h : (x, y) ∈ a.space) (h' : (x, z) ∈ a.space) : y = z := by
  apply sub_eq_zero.mp
  apply a.right
  simpa only [Prod.mk_sub_mk, sub_self] using a.space.sub_mem h h'

private theorem exists_extension : ∃ L : π.Space →ₗ[ℂ] τ.Space, ∀ x y, (x,y) ∈ a.space → L x = y := by
  let p := (LinearMap.fst ℂ π.Space τ.Space).comp a.space.subtype
  have hp : Function.Injective p := by
    intro x y he
    exact Subtype.ext (Prod.ext he (a.unique x.property (show (x.val.1, y.val.2) ∈ a.space from
      by rw [show x.val.1 = y.val.1 from he]; exact y.property)))
  obtain ⟨i, hi⟩ := p.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hp)
  refine ⟨((LinearMap.snd ℂ π.Space τ.Space).comp a.space.subtype).comp i, fun x y h => ?_⟩
  exact congrArg (fun z : a.space => z.val.2) (DFunLike.congr_fun hi ⟨(x,y),h⟩)

/-- An algebraic extension of the graph map. Its values outside the domain are arbitrary. -/
def extension : π.Space →ₗ[ℂ] τ.Space := a.exists_extension.choose

theorem extension_eq {x y} (h : (x,y) ∈ a.space) : a.extension x = y :=
  a.exists_extension.choose_spec x y h

end

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup} {x : P.ComplexDual}
  {F : P.normalizedInductionSmooth σ x}

local notation "K" => R.maximalCompact

private def evOne : P.normalizedInductionSmooth σ x →ₗ[ℂ] σ.Space :=
  (LinearMap.proj (1 : G)).comp (P.normalizedInductionSmooth σ x).subtype

private theorem compact_value (hF : F ∈ kFiniteVectors (Ind P σ x) K) (k : K) :
    F.val k ∈ kFiniteVectors σ.toFrechet.linearRepresentation P.zeroLevi.maximalCompact := by
  have := (mem_kFiniteVectors_iff _ _ _).mp hF
  change FiniteDimensional ℂ (Submodule.span ℂ
    (Set.range fun j : P.zeroLevi.maximalCompact => σ.action j (F.val k)))
  apply Submodule.finiteDimensional_of_le (S₂ :=
    (Submodule.span ℂ (Set.range fun j : K => Ind P σ x j F)).map evOne)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have hj : j.val ∈ R.maximalCompact.subgroupOf P.zeroLeviSubgroup := by
    rw [← P.zeroLevi_maximalCompact]
    exact j.property
  let m : K := ⟨((j : P.zeroLeviSubgroup) : G), hj⟩
  refine ⟨_, Submodule.subset_span ⟨m * k⁻¹, rfl⟩, ?_⟩
  change F.val (((m : G) * (k : G)⁻¹)⁻¹ * 1) = σ.action j (F.val k)
  rw [mul_one, mul_inv_rev, inv_inv]
  have he := ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth F.property (k : G)
    ((j.val⁻¹ : P.zeroLeviSubgroup) : G) (j.val⁻¹).property
  change F.val _ = σ.action (j.val⁻¹)⁻¹ (F.val k) at he
  rw [inv_inv] at he
  exact he

private theorem compact_continuous (hF : F ∈ kFiniteVectors (Ind P σ x) K)
    (L : σ.Space →ₗ[ℂ] τ.Space) : Continuous (fun k : K => L (F.val k)) := by
  have := (mem_kFiniteVectors_iff _ _ _).mp hF
  let V := (Submodule.span ℂ (Set.range fun j : K => Ind P σ x j F)).map evOne
  have h (k : K) : F.val k ∈ V := by
    refine ⟨_, Submodule.subset_span ⟨k⁻¹,rfl⟩, ?_⟩
    change F.val (((k : G)⁻¹)⁻¹ * 1) = F.val k
    rw [inv_inv, mul_one]
  exact (L.comp V.subtype).continuous_of_finiteDimensional.comp
    ((P.normalizedInductionCompactRestriction σ x F).continuous.subtype_mk h)

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

private theorem realize (τ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup) (x : P.ComplexDual) :
    ∃ T : (K → τ.Space) →ₗ[ℂ] P.normalizedInductionSpace τ x,
      ∀ (ψ : C(K, τ.Space)) (hψ : P.IsCompactCovariant τ ψ), T ψ = P.compactPictureVector x hψ := by
  let c : C(K, τ.Space) →ₗ[ℂ] (K → τ.Space) :=
    { toFun := fun f => ⇑f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  obtain ⟨i, hi⟩ := c.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ h => ContinuousMap.ext (congrFun h)))
  let V := P.normalizedInductionSpace τ x
  obtain ⟨j, hj⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  refine ⟨j.comp ((ContinuousMap.toLp 2 R.maximalCompactHaar ℂ).toLinearMap.comp i), fun ψ hψ => ?_⟩
  change j (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ (i (c ψ))) = _
  rw [show i (c ψ) = ψ from DFunLike.congr_fun hi ψ]
  exact DFunLike.congr_fun hj (P.compactPictureVector x hψ)

set_option maxHeartbeats 800000 in
/-- Lift a compact-finite input on `K`, retaining covariance and compact finiteness
in the induced Hilbert representation. -/
theorem exists_compact (a : PrincipalGraph P.zeroLevi σ τ)
    (hF : F ∈ kFiniteVectors (Ind P σ x) K) :
    ∃ (ψ : C(K, τ.Space)) (hψ : P.IsCompactCovariant τ ψ),
      (∀ k : K, (F.val k, ψ k) ∈ a.space) ∧ P.compactPictureVector x hψ ∈
        kFiniteVectors (P.normalizedInduction τ x).toFrechet.linearRepresentation K := by
  let L := a.extension
  let ψ : C(K, τ.Space) := ⟨_, compact_continuous hF L⟩
  have hm (k : K) : (F.val k, ψ k) ∈ a.space := by
    obtain ⟨y, hy⟩ := a.dom _ (compact_value hF k)
    exact (show ψ k = y from a.extension_eq hy).symm ▸ hy
  have hψ : P.IsCompactCovariant τ ψ := by
    intro k m hk hm'
    apply a.unique (hm (k * ⟨m,hk⟩))
    change (F.val ((k : G) * m), _) ∈ a.space
    rw [ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth F.property _ m hm']
    exact a.stable _ _ _ (hm k)
  refine ⟨ψ,hψ,hm, ?_⟩
  change FiniteDimensional ℂ (Submodule.span ℂ
    (Set.range fun k : K => P.normalizedInductionRep τ x k (P.compactPictureVector x hψ)))
  obtain ⟨T,hT⟩ := realize τ x
  let S : P.normalizedInductionSmooth σ x →ₗ[ℂ] (K → τ.Space) :=
    LinearMap.pi fun k => L.comp ((LinearMap.proj (k : G)).comp (P.normalizedInductionSmooth σ x).subtype)
  have := (mem_kFiniteVectors_iff _ _ _).mp hF
  apply Submodule.finiteDimensional_of_le (S₂ :=
    (Submodule.span ℂ (Set.range fun j : K => Ind P σ x j F)).map (T.comp S))
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  refine ⟨_, Submodule.subset_span ⟨k,rfl⟩, ?_⟩
  change T (S (Ind P σ x k F)) = P.normalizedInductionRep τ x k (P.compactPictureVector x hψ)
  rw [ParabolicPair.normalizedInductionRep_compactPictureVector, ← hT]
  congr 1
  funext j
  exact (ParabolicPair.compactTranslate_apply_compact k hψ j).symm

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.PrincipalGraph
