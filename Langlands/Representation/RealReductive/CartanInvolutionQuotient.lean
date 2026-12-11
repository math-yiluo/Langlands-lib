import Langlands.Representation.RealReductive.ExteriorCartanInvolution
import Langlands.Representation.RealReductive.CompactCartanWeightSubquotient
import Langlands.Representation.RealReductive.CompactCartanLowestWeightQuotient

/-! # The Cartan involution on a cyclic weight quotient -/

noncomputable section

open scoped TensorProduct
open Langlands.Archimedean
open private weightFilter_fixes weightFilter_kills weightFilter_intertwines from
  Langlands.Representation.RealReductive.CompactCartanWeightSubquotient
open private continuous_subrepresentation_coefficient hasDerivAt_subrepresentation_coefficient
  exists_coatom_subrepresentation quotient_irreducible_of_isCoatom lie_mem_of_hasDerivAt_coefficient from
  Langlands.Representation.RealReductive.CompactCartanLowestWeightQuotient

set_option autoImplicit false

universe u v s

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)
  {V : Type s} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

/-- An involution of a module that intertwines the derivative action with its
twist by the complex-linear Cartan involution. -/
def IsCartanInvolutionOn (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (J : Module.End ℂ V) : Prop :=
  Function.Involutive J ∧ ∀ X x, J (d X x) = d (R.complexLieCartan X) (J x)

private theorem weightFilter_mem_subrepresentation
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hd : ∀ (X : R.lieAlgebra) (x : V) (ℓ : Module.Dual ℂ V),
      HasDerivAt (fun t : ℝ => ℓ (ρ (R.exp (t • X)) x)) (ℓ (d ((1 : ℂ) ⊗ₜ[ℝ] X) x)) 0)
    (T : Subrepresentation ρ) (η : 𝔱 →ₗ[ℝ] ℂ) (l : List (𝔱 →ₗ[ℝ] ℂ))
    (x : V) (hx : x ∈ T) :
    weightFilter (fun X : 𝔱 => d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))) η l x ∈ T := by
  let dT := R.subrepresentationLieActionOfExpDerivative d hd T
  let aT (X : 𝔱) := dT ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))
  let a (X : 𝔱) := d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))
  have h : (weightFilter aT η l ⟨x, hx⟩ : V) = weightFilter a η l x :=
    weightFilter_intertwines aT a T.toSubmodule.subtype (fun _ _ => rfl) η l ⟨x, hx⟩
  change weightFilter a η l x ∈ T
  rw [← h]
  exact (weightFilter aT η l ⟨x, hx⟩).2

private theorem weightFilter_mem_line_of_unique_weight
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V) (wt : ι → 𝔱 →ₗ[ℝ] ℂ)
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hb : ∀ i, b i ∈ R.compactCartanWeightSpace d (wt i))
    [DecidableEq (𝔱 →ₗ[ℝ] ℂ)] {η : 𝔱 →ₗ[ℝ] ℂ} {i₀ : ι}
    (huniq : ∀ i, wt i = η → i = i₀) :
    ∀ x : V, weightFilter (fun X : 𝔱 => d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))) η
      ((Finset.univ.image wt).erase η).toList x ∈ ℂ ∙ b i₀ := by
  classical
  let a (X : 𝔱) := d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))
  let l := ((Finset.univ.image wt).erase η).toList
  let P := weightFilter a η l
  have h : (⊤ : Submodule ℂ V) ≤ (ℂ ∙ b i₀).comap P := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change P (b i) ∈ ℂ ∙ b i₀
    by_cases hwt : wt i = η
    · have hfix : P (b i) = b i :=
        weightFilter_fixes a η l (by simp [l]) _ (hwt ▸ (R.mem_compactCartanWeightSpace.mp (hb i)))
      rw [hfix, huniq i hwt]
      exact Submodule.mem_span_singleton_self _
    · have hl : wt i ∈ l := Finset.mem_toList.mpr
        (Finset.mem_erase.mpr ⟨hwt, Finset.mem_image_of_mem wt (Finset.mem_univ i)⟩)
      rw [show P (b i) = 0 from
        weightFilter_kills a η (wt i) l hl _ (R.mem_compactCartanWeightSpace.mp (hb i))]
      exact Submodule.zero_mem _
  intro x
  exact h (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ V))

/-- A finite-dimensional cyclic orbit span whose generator lies in a
one-dimensional compact Cartan weight space has a unique maximal
subrepresentation. A Cartan involution preserving the generator line
descends to the irreducible quotient. -/
theorem exists_irreducibleQuotientOfOrbitSpan_withCartanInvolution
    {ι : Type*} [Fintype ι] [FiniteDimensional ℂ V]
    (b : Module.Basis ι ℂ V) (wt : ι → 𝔱 →ₗ[ℝ] ℂ)
    (h𝔱 : R.IsCompactCartan 𝔱)
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hc : ∀ (x : V) (ℓ : Module.Dual ℂ V), Continuous fun g => ℓ (ρ g x))
    (hd : ∀ (X : R.lieAlgebra) (x : V) (ℓ : Module.Dual ℂ V),
      HasDerivAt (fun t : ℝ => ℓ (ρ (R.exp (t • X)) x)) (ℓ (d ((1 : ℂ) ⊗ₜ[ℝ] X) x)) 0)
    (J : Module.End ℂ V) (hJ : R.IsCartanInvolutionOn d J)
    (hJρ : ∀ g x, J (ρ g x) = ρ (R.cartan g) (J x))
    (hb : ∀ i, b i ∈ R.compactCartanWeightSpace d (wt i))
    {η : 𝔱 →ₗ[ℝ] ℂ} (hη : ∃! i, wt i = η)
    (f : V) (hf : f ≠ 0) (hfw : f ∈ R.compactCartanWeightSpace d η) :
    let S := FiniteVectors.orbitSubrepresentation ρ f
    ∃ (W : Type s) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρW : Representation ℂ G W) (dW : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)
      (p : S.toSubmodule →ₗ[ℂ] W) (JW : Module.End ℂ W) (ε : ℂ),
      ρW.IsIrreducible ∧
      (∀ (z : W) (ℓ : Module.Dual ℂ W), Continuous fun g => ℓ (ρW g z)) ∧
      (∀ (X : R.lieAlgebra) (z : W) (ℓ : Module.Dual ℂ W),
        HasDerivAt (fun t : ℝ => ℓ (ρW (R.exp (t • X)) z)) (ℓ (dW ((1 : ℂ) ⊗ₜ[ℝ] X) z)) 0) ∧
      p ⟨f, FiniteVectors.self_mem_orbitSpan ρ f⟩ ≠ 0 ∧ Function.Surjective p ∧
      (∀ Y x, p (R.subrepresentationLieActionOfExpDerivative d hd S Y x) = dW Y (p x)) ∧
      R.IsCartanInvolutionOn dW JW ∧ ε * ε = 1 ∧
      JW (p ⟨f, FiniteVectors.self_mem_orbitSpan ρ f⟩) =
        ε • p ⟨f, FiniteVectors.self_mem_orbitSpan ρ f⟩ := by
  classical
  obtain ⟨i₀, _, huniq⟩ := hη
  let S := FiniteVectors.orbitSubrepresentation ρ f
  let z : S.toSubmodule := ⟨f, FiniteVectors.self_mem_orbitSpan ρ f⟩
  let a (X : 𝔱) := d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))
  let l := ((Finset.univ.image wt).erase η).toList
  let P := weightFilter a η l
  have hfix (x : V) (hx : x ∈ R.compactCartanWeightSpace d η) : P x = x :=
    weightFilter_fixes a η l (by simp [l]) _ (R.mem_compactCartanWeightSpace.mp hx)
  have hrange := R.weightFilter_mem_line_of_unique_weight b wt d hb huniq
  have hline : ℂ ∙ f = ℂ ∙ b i₀ := by
    have hmem : f ∈ ℂ ∙ b i₀ := hfix f hfw ▸ hrange f
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc0 : c ≠ 0 := fun h => hf (hc.symm.trans (by simp [h]))
    rw [← hc]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc0) _
  have hJfwt : J f ∈ R.compactCartanWeightSpace d η := by
    apply R.mem_compactCartanWeightSpace.mpr
    intro X
    have hX : R.complexLieCartan ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) =
        (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra) := by
      rw [complexLieCartan_tmul, R.mem_realKAlgebra_iff_lieCartan.mp (h𝔱.2 X.2)]
    rw [← hX, ← hJ.2, R.mem_compactCartanWeightSpace.mp hfw X, map_smul]
  have hJf : J f ∈ ℂ ∙ f := by
    rw [hline, ← hfix (J f) hJfwt]
    exact hrange (J f)
  obtain ⟨ε, hε⟩ := Submodule.mem_span_singleton.mp hJf
  have hεsq : ε * ε = 1 := by
    have h := hJ.1 f
    nth_rewrite 1 [← hε] at h
    rw [map_smul, ← hε, smul_smul] at h
    exact (smul_left_injective ℂ hf) (h.trans (one_smul ℂ f).symm)
  have hJS (x : V) (hx : x ∈ S) : J x ∈ S := by
    change x ∈ Submodule.span ℂ (Set.range fun g => ρ g f) at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      rw [hJρ, ← hε, map_smul]
      exact S.toSubmodule.smul_mem _ (Submodule.subset_span ⟨R.cartan g, rfl⟩)
    | zero => rw [map_zero]; exact S.toSubmodule.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact S.toSubmodule.add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact S.toSubmodule.smul_mem a hx
  let JS := J.restrict hJS
  have hJSinv : Function.Involutive JS := fun x => Subtype.ext (hJ.1 x)
  let dS := R.subrepresentationLieActionOfExpDerivative d hd S
  let hdS := hasDerivAt_subrepresentation_coefficient R d hd S
  let aS (X : 𝔱) := dS ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))
  let PS := weightFilter aS η l
  have hPS (x : S.toSubmodule) : (PS x : V) = P x :=
    weightFilter_intertwines aS a S.toSubmodule.subtype (fun _ _ => rfl) η l x
  have hz : z ≠ 0 := fun h => hf (congrArg Subtype.val h)
  have hPz : PS z = z := Subtype.ext ((hPS z).trans (hfix f hfw))
  have hproper (T : Subrepresentation S.toRepresentation) (hT : T ≠ ⊤) :
      T.toSubmodule ≤ LinearMap.ker PS := by
    intro x hx
    rw [LinearMap.mem_ker]
    by_contra hn
    have hmem : (PS x : V) ∈ ℂ ∙ f := by rw [hPS, hline]; exact hrange x
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hcS : c • z = PS x := Subtype.ext hc
    have hc0 : c ≠ 0 := fun h => hn (hcS.symm.trans (by simp [h]))
    have hPT : PS x ∈ T := R.weightFilter_mem_subrepresentation dS hdS T η l x hx
    have hzT : z ∈ T := by
      rw [← inv_smul_smul₀ hc0 z, hcS]
      exact T.toSubmodule.smul_mem c⁻¹ hPT
    apply hT
    apply top_unique
    rintro ⟨y, hy⟩ htop
    clear htop
    change y ∈ Submodule.span ℂ (Set.range fun g => ρ g f) at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      exact T.apply_mem_toSubmodule g hzT
    | zero => exact T.toSubmodule.zero_mem
    | add x y _ _ hx hy => exact T.toSubmodule.add_mem hx hy
    | smul a x _ hx => exact T.toSubmodule.smul_mem a hx
  let : Nontrivial S.toSubmodule := ⟨⟨z, 0, hz⟩⟩
  obtain ⟨T, hT⟩ := exists_coatom_subrepresentation S.toRepresentation inferInstance
  let U : Subrepresentation S.toRepresentation :=
    { toSubmodule := T.toSubmodule.comap JS
      apply_mem_toSubmodule g x hx := by
        change JS (S.toRepresentation g x) ∈ T
        rw [show JS (S.toRepresentation g x) = S.toRepresentation (R.cartan g) (JS x) from
          Subtype.ext (hJρ g x)]
        exact T.apply_mem_toSubmodule (R.cartan g) hx }
  have hU : U ≠ ⊤ := by
    intro hU
    apply hT.1
    apply top_unique
    intro x _
    have hx : JS x ∈ U := hU ▸ trivial
    change JS (JS x) ∈ T at hx
    simpa only [hJSinv x] using hx
  have hsup : T ⊔ U ≠ ⊤ := by
    intro h
    have hle := sup_le (hproper T hT.1) (hproper U hU)
    have hz' : z ∈ (T ⊔ U).toSubmodule := h ▸ Submodule.mem_top
    exact hz (hPz ▸ LinearMap.mem_ker.mp (hle hz'))
  have hUT : U ≤ T := by
    have heq : T ⊔ U = T := by
      by_contra hne
      exact hsup (hT.2 _ (lt_of_le_of_ne le_sup_left (Ne.symm hne)))
    exact heq ▸ le_sup_right
  have hJT (x : S.toSubmodule) (hx : x ∈ T) : JS x ∈ T :=
    hUT (show JS (JS x) ∈ T by rw [hJSinv x]; exact hx)
  let p := T.toSubmodule.mkQ
  let JW := T.toSubmodule.liftQ (p.comp JS) (fun x hx =>
    (Submodule.Quotient.mk_eq_zero _).mpr (hJT x hx))
  let hdT : ∀ X, T.toSubmodule ≤ T.toSubmodule.comap (dS X) :=
    fun X x hx => lie_mem_of_hasDerivAt_coefficient R dS hdS T X x hx
  let dW := quotientLieAction dS T.toSubmodule hdT
  refine ⟨_, inferInstance, inferInstance, inferInstance, T.quotient, dW, p, JW, ε,
    quotient_irreducible_of_isCoatom T hT, ?_, ?_, ?_, T.toSubmodule.mkQ_surjective, fun _ _ => rfl,
    ⟨?_, ?_⟩, hεsq, ?_⟩
  · intro y ℓ
    obtain ⟨x, rfl⟩ := T.toSubmodule.mkQ_surjective y
    exact continuous_subrepresentation_coefficient hc S x (ℓ.comp p)
  · intro X y ℓ
    obtain ⟨x, rfl⟩ := T.toSubmodule.mkQ_surjective y
    exact hdS X x (ℓ.comp p)
  · intro h
    have hzT : z ∈ T := (Submodule.Quotient.mk_eq_zero T.toSubmodule).mp h
    exact hz (hPz ▸ LinearMap.mem_ker.mp (hproper T hT.1 hzT))
  · intro y
    obtain ⟨x, rfl⟩ := T.toSubmodule.mkQ_surjective y
    change p (JS (JS x)) = p x
    rw [hJSinv x]
  · intro X y
    obtain ⟨x, rfl⟩ := T.toSubmodule.mkQ_surjective y
    change p (JS (dS X x)) = p (dS (R.complexLieCartan X) (JS x))
    rw [show JS (dS X x) = dS (R.complexLieCartan X) (JS x) from Subtype.ext (hJ.2 X x)]
  · change p (JS z) = ε • p z
    rw [show JS z = ε • z from Subtype.ext hε.symm, map_smul]

end Langlands.RealReductive.RealReductiveGroup
