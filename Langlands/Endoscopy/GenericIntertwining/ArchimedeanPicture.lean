import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlat
import Langlands.Representation.Archimedean.AdmissibleStableFinite
import Langlands.Representation.RealReductive.InductionFrobenius
import Langlands.Representation.RealReductive.Bridge.HarishChandraOrthogonalSum

/-! # Fixed smooth pictures and finite expansions of varying intertwiners -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean
open scoped Matrix

universe u v b c d i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,c} Q.zeroLeviSubgroup}
  {δ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {ν : P.ComplexDual} {μ : Q.ComplexDual} {ξ : S.ComplexDual}

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

section Transport

variable (x : P.ComplexDual) (y : Q.ComplexDual)
  (A : (Ind P σ ν).IntertwiningMap (Ind Q τ μ))

/-- Read an operator between two induced representations on the fixed fibers at `x` and `y`. -/
def inPicture : P.normalizedInductionSmooth σ x →ₗ[ℂ] Q.normalizedInductionSmooth τ y :=
  (flatTransport τ μ y).toLinearMap.comp (A.toLinearMap.comp (flatTransport σ x ν).toLinearMap)

theorem inPicture_apply (F : P.normalizedInductionSmooth σ x) :
    inPicture x y A F = flatTransport τ μ y (A (flatTransport σ x ν F)) := rfl

@[simp] theorem inPicture_base (F : P.normalizedInductionSmooth σ ν) :
    inPicture ν μ A F = A F := by
  simp only [inPicture_apply, flatTransport_self]

theorem inPicture_comp (z : S.ComplexDual)
    (B : (Ind Q τ μ).IntertwiningMap (Ind S δ ξ)) (F : P.normalizedInductionSmooth σ x) :
    inPicture x z (B.comp A) F = inPicture y z B (inPicture x y A F) := by
  simp only [inPicture_apply, flatTransport_trans, flatTransport_self]
  rfl

theorem inPicture_smul (a : ℂ) (F : P.normalizedInductionSmooth σ x) :
    inPicture x y (a • A) F = a • inPicture x y A F := by
  exact map_smul (flatTransport τ μ y) a (A (flatTransport σ x ν F))

theorem inPicture_ind (k : R.maximalCompact) (F : P.normalizedInductionSmooth σ x) :
    inPicture x y A (Ind P σ x k F) = Ind Q τ y k (inPicture x y A F) := by
  rw [inPicture_apply, flatTransport_ind, A.isIntertwining _ _ k, flatTransport_ind,
    inPicture_apply]

theorem inPicture_kFinite {F : P.normalizedInductionSmooth σ x}
    (hF : F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact) :
    inPicture x y A F ∈ kFiniteVectors (Ind Q τ y) R.maximalCompact :=
  map_mem_kFiniteVectors_of_intertwines_subgroup (inPicture x y A) R.maximalCompact
    (inPicture_ind x y A) hF

end Transport

theorem embed_injective (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual) :
    Function.Injective (P.normalizedInductionEmbed σ ν) := by
  intro F F' h
  have he : P.normalizedInductionCompactRestriction σ ν F =
      P.normalizedInductionCompactRestriction σ ν F' :=
    ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) R.maximalCompactHaar (congrArg Subtype.val h)
  exact ext_compact σ ν fun k => congrArg (fun f : C(R.maximalCompact, σ.Space) => f k) he

private theorem continuous_matrix_of_embedding {K V H : Type*} [Group K] [TopologicalSpace K]
    [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {ρ : Representation ℂ K V} (L : V →ₗ[ℂ] H) (hL : Function.Injective L)
    (hc : ∀ v, Continuous fun k => L (ρ k v)) (W : Subrepresentation ρ)
    [FiniteDimensional ℂ W.toSubmodule] : Continuous (KFiniteDual.subMatrix W) := by
  let J := L.comp W.toSubmodule.subtype
  have hJ : Function.Injective J := hL.comp Subtype.val_injective
  let e := LinearEquiv.ofInjective J hJ
  let b := Module.finBasis ℂ W.toSubmodule
  refine continuous_matrix fun i j => ?_
  let C := ((b.coord i).comp e.symm.toLinearMap).toContinuousLinearMap
  let f (k : K) : J.range := e (W.toRepresentation k (b j))
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact hc (b j).val
  exact (C.continuous.comp hf).congr fun k => by
    change b.coord i (e.symm (e (W.toRepresentation k (b j)))) = _
    rw [LinearEquiv.symm_apply_apply, KFiniteDual.subMatrix_apply, Module.Basis.coord_apply]

private theorem continuous_orbit_matrix
    (W : Subrepresentation ((Ind P σ ν).comp R.maximalCompact.subtype))
    [FiniteDimensional ℂ W.toSubmodule] : Continuous (KFiniteDual.subMatrix W) := by
  refine continuous_matrix_of_embedding _ (embed_injective σ ν) ?_ W
  intro F
  refine ((P.continuous_normalizedInductionRep_embed σ ν F).comp
    continuous_subtype_val).congr fun k => ?_
  exact P.normalizedInductionRep_embed σ ν k F

section Family

variable {ι : Type i} {p : ι → P.ComplexDual} {q : ι → Q.ComplexDual}
  (x : P.ComplexDual) (y : Q.ComplexDual)
  (A : ∀ t, (Ind P σ (p t)).IntertwiningMap (Ind Q τ (q t)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- All outputs of a family on one compact-finite input lie in a single
finite-dimensional space, even if the exponents and intertwiners vary arbitrarily. -/
theorem finiteDimensional_inPicture
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    {F : P.normalizedInductionSmooth σ x}
    (hF : F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun t => inPicture x y (A t) F)) := by
  let W := FiniteVectors.orbitSubrepresentation ((Ind P σ x).comp R.maximalCompact.subtype) F
  have hW : FiniteDimensional ℂ W.toSubmodule := hF
  have : Module.Free ℂ W.toSubmodule := Module.Free.of_divisionRing ℂ W.toSubmodule
  let n := Module.finrank ℂ W.toSubmodule
  let D := KFiniteDual.subMatrix W
  let H := intertwiners (Q.normalizedInduction τ y).action R.maximalCompact n D
  have hH : FiniteDimensional ℂ H :=
    Q.isAdmissible_normalizedInduction τ y ha n D (continuous_orbit_matrix W)
  let v₀ : W.toSubmodule := ⟨F, FiniteVectors.self_mem_orbitSpan _ F⟩
  let v := (Module.finBasis ℂ W.toSubmodule).equivFun v₀
  let E : H →ₗ[ℂ] Q.normalizedInductionSpace τ y :=
    { toFun := fun T => T.val v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let U := Submodule.span ℂ (Set.range fun t => inPicture x y (A t) F)
  let L := Q.normalizedInductionEmbed τ y
  have hU : U ≤ E.range.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    let T := L.comp ((inPicture x y (A t)).comp (subInclusion W).val)
    have hT : T ∈ H := by
      intro k v'
      change L (inPicture x y (A t) ((subInclusion W).val (D k *ᵥ v'))) =
        Q.normalizedInductionRep τ y k (L (inPicture x y (A t) ((subInclusion W).val v')))
      rw [(subInclusion W).property k v']
      exact (congrArg L (inPicture_ind x y (A t) k _)).trans
        (Q.normalizedInductionRep_embed τ y k _).symm
    refine ⟨⟨T, hT⟩, ?_⟩
    exact congrArg (fun f => L (inPicture x y (A t) f)) (subInclusion_apply W v₀)
  let M : U →ₗ[ℂ] E.range := (L.domRestrict U).codRestrict E.range fun w => hU w.property
  have hM : Function.Injective M := by
    intro v w h
    exact Subtype.ext (embed_injective τ y (congrArg (fun r : E.range => r.val) h))
  have : FiniteDimensional ℂ E.range := LinearMap.finiteDimensional_range E
  exact Module.Finite.of_injective M hM

private theorem expansion {V H : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (J : V →ₗ[ℂ] H) (hJ : Function.Injective J)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] :
    ∃ (n : ℕ) (B : Fin n → U) (L : Fin n → H →L[ℂ] ℂ),
      ∀ v ∈ U, v = ∑ j, L j (J v) • (B j).val := by
  let e := Submodule.equivMapOfInjective J hJ U
  let b := Module.finBasis ℂ U
  have he (j : Fin (Module.finrank ℂ U)) :
      ∃ l : H →L[ℂ] ℂ, ∀ u : U, l (J u) = b.repr u j := by
    let c := ((b.coord j).comp e.symm.toLinearMap).toContinuousLinearMap
    obtain ⟨l, hl, -⟩ := exists_extension_norm_eq (U.map J) c
    refine ⟨l, fun u => (hl (e u)).trans ?_⟩
    change b.coord j (e.symm (e u)) = _
    rw [LinearEquiv.symm_apply_apply, Module.Basis.coord_apply]
  choose L hL using he
  refine ⟨_, b, L, ?_⟩
  intro v hv
  let u : U := ⟨v, hv⟩
  change u.val = ∑ j, L j (J u.val) • (b j).val
  simp only [hL]
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr u).symm

/-- A finite expansion using fixed compact-finite smooth sections and
continuous linear forms on Hilbert induction. -/
theorem inPicture_expansion
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    {F : P.normalizedInductionSmooth σ x}
    (hF : F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact) :
    ∃ (n : ℕ) (B : Fin n → Q.normalizedInductionSmooth τ y)
      (L : Fin n → Q.normalizedInductionSpace τ y →L[ℂ] ℂ),
      (∀ j, B j ∈ kFiniteVectors (Ind Q τ y) R.maximalCompact) ∧
      ∀ t, inPicture x y (A t) F =
        ∑ j, L j (Q.normalizedInductionEmbed τ y (inPicture x y (A t) F)) • B j := by
  let U := Submodule.span ℂ (Set.range fun t => inPicture x y (A t) F)
  have hU : FiniteDimensional ℂ U := finiteDimensional_inPicture x y A ha hF
  have hK : U ≤ kFiniteVectors (Ind Q τ y) R.maximalCompact := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    exact inPicture_kFinite x y (A t) hF
  obtain ⟨n, B, L, h⟩ := expansion _ (embed_injective τ y) U
  exact ⟨n, fun j => (B j).val, L, fun j => hK (B j).property,
    fun t => h _ (Submodule.subset_span ⟨t, rfl⟩)⟩

/-- Pairing with a varying linear form preserves any scalar property
closed under finite sums and products, tested on fixed vectors.
The second family need only be tested on compact-finite vectors. -/
theorem inPicture_pairing
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    {F : P.normalizedInductionSmooth σ x}
    (hF : F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact)
    (Λ : ι → Module.Dual ℂ (Q.normalizedInductionSmooth τ y))
    (C : (ι → ℂ) → Prop)
    (hs : ∀ (n : ℕ) (f : Fin n → ι → ℂ), (∀ j, C (f j)) → C (∑ j, f j))
    (hm : ∀ f g, C f → C g → C (f * g))
    (hA : ∀ L : Q.normalizedInductionSpace τ y →L[ℂ] ℂ,
      C (fun t => L (Q.normalizedInductionEmbed τ y (inPicture x y (A t) F))))
    (hΛ : ∀ B ∈ kFiniteVectors (Ind Q τ y) R.maximalCompact, C (fun t => Λ t B)) :
    C (fun t => Λ t (inPicture x y (A t) F)) := by
  obtain ⟨n, B, L, hB, h⟩ := inPicture_expansion x y A ha hF
  let f := fun j t => L j (Q.normalizedInductionEmbed τ y (inPicture x y (A t) F))
  let g := fun j t => Λ t (B j)
  have he : (fun t => Λ t (inPicture x y (A t) F)) = ∑ j, (f j * g j) := by
    funext t
    rw [h t, map_sum, Finset.sum_apply]
    simp only [map_smul, smul_eq_mul, Pi.mul_apply, f, g]
  rw [he]
  exact hs n _ fun j => hm _ _ (hA (L j)) (hΛ (B j) (hB j))

end Family

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
