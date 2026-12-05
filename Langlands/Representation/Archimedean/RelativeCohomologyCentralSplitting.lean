import Langlands.Representation.Archimedean.RelativeCohomologyCharacter
import Langlands.Representation.Archimedean.RelativeCohomologyTensorCoefficients
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-! # Central characters and relative cohomology with tensor coefficients

Let `z : Z → K` be a homomorphism into the group of a Harish-Chandra pair whose image acts
trivially on the Lie algebra by the adjoint action. Every `K`-equivariant cochain then takes values
in vectors fixed by `z`.

- `cohomologyMap_bijective_of_forall_mem_range`: an injective coefficient intertwiner `f` such
  that every cochain takes values in the range of `f` induces bijections on relative cohomology.
- `cohomologyMap_tensorRight_bijective`: if `z` acts on `E` through `χ⁻¹` and `g : X → V` is an
  injective intertwiner whose range contains the vectors on which `z` acts through `χ`, then
  `g ⊗ 1 : X ⊗ E → V ⊗ E` induces bijections on relative cohomology.
- `iSupIndep_characterVectors`: the character spaces of a commutative group representation are
  independent.
- `tensorCharacterSum_bijective`: if `E` is finite-dimensional and is the internal direct sum of
  the spaces `E_{c i}` on which `z` acts through `c i`, then the inclusions induce a bijection
  `⨁_i H^q(V ⊗ E_{c i}) → H^q(V ⊗ E)`.

See `RelativeCohomologyCentralSplitting.md`.
-/

noncomputable section

open scoped BigOperators DirectSum TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

section Lifting

variable {K L X Y : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (P : HarishChandraPair K L)
  {ρX : Representation ℂ K X} {πX : L →ₗ⁅ℂ⁆ Module.End ℂ X}
  {ρY : Representation ℂ K Y} {πY : L →ₗ⁅ℂ⁆ Module.End ℂ Y}
  (f : coefficientIntertwiners ρX πX ρY πY) (hf : Function.Injective f.1)

/-- The lift through an injective map `f` of an alternating map with values in the range
of `f`. -/
def liftAlternating {q : ℕ} (c : L [⋀^Fin q]→ₗ[ℂ] Y) (hc : ∀ x, c x ∈ LinearMap.range f.1) :
    L [⋀^Fin q]→ₗ[ℂ] X :=
  (LinearEquiv.ofInjective f.1 hf).symm.toLinearMap.compAlternatingMap
    (c.codRestrict (LinearMap.range f.1) hc)

theorem apply_liftAlternating {q : ℕ} (c : L [⋀^Fin q]→ₗ[ℂ] Y)
    (hc : ∀ x, c x ∈ LinearMap.range f.1) (x : Fin q → L) :
    f.1 (liftAlternating f hf c hc x) = c x :=
  LinearEquiv.ofInjective_symm_apply f.1 (h := hf) ⟨c x, hc x⟩

theorem compAlternatingMap_liftAlternating {q : ℕ} (c : L [⋀^Fin q]→ₗ[ℂ] Y)
    (hc : ∀ x, c x ∈ LinearMap.range f.1) :
    f.1.compAlternatingMap (liftAlternating f hf c hc) = c :=
  AlternatingMap.ext (apply_liftAlternating f hf c hc)

/-- The lift of a cochain is a cochain. -/
theorem liftAlternating_mem_cochains {q : ℕ} {c : L [⋀^Fin q]→ₗ[ℂ] Y}
    (hc : ∀ x, c x ∈ LinearMap.range f.1) (hcc : c ∈ P.cochains ρY πY q) :
    liftAlternating f hf c hc ∈ P.cochains ρX πX q := by
  obtain ⟨hK, hL⟩ := mem_coefficientIntertwiners.mp f.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x i hi
    apply hf
    rw [apply_liftAlternating, map_zero, hcc.1.1 x i hi]
  · intro y hy x
    apply hf
    simpa only [hL, apply_liftAlternating, map_sum] using hcc.1.2 y hy x
  · intro k x
    apply hf
    simpa only [hK, apply_liftAlternating] using hcc.2 k x

/-- A coefficient intertwiner commutes with the Chevalley–Eilenberg differential. -/
theorem apply_chevalleyEilenbergDifferential (q : ℕ) (w : L [⋀^Fin q]→ₗ[ℂ] X)
    (x : Fin (q + 1) → L) :
    f.1 (chevalleyEilenbergDifferential πX q w x) =
      chevalleyEilenbergDifferential πY q (f.1.compAlternatingMap w) x := by
  simp only [chevalleyEilenbergDifferential_apply, LinearMap.compAlternatingMap_apply,
    map_add, map_sum, map_zsmul, (mem_coefficientIntertwiners.mp f.2).2]

include hf in
/-- **Lifting criterion**: if `f` is injective and every cochain of every degree with
coefficients in `Y` takes values in the range of `f`, then `f` induces bijections on relative
cohomology. -/
theorem cohomologyMap_bijective_of_forall_mem_range
    (h : ∀ (q : ℕ) (c : L [⋀^Fin q]→ₗ[ℂ] Y), c ∈ P.cochains ρY πY q →
      ∀ x, c x ∈ LinearMap.range f.1)
    (q : ℕ) : Function.Bijective (P.cohomologyMap f q) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    change Submodule.Quotient.mk (⟨f.1.compAlternatingMap c.1, _⟩ : P.cocycles ρY πY q) = 0
      at ha
    rw [Submodule.Quotient.mk_eq_zero] at ha
    rw [Submodule.Quotient.mk_eq_zero]
    cases q with
    | zero =>
      change _ ∈ (⊥ : Submodule ℂ (P.cocycles ρY πY 0)) at ha
      change c ∈ (⊥ : Submodule ℂ (P.cocycles ρX πX 0))
      rw [Submodule.mem_bot] at ha ⊢
      apply Subtype.ext
      apply AlternatingMap.ext
      intro x
      apply hf
      have h0 := congrArg (fun t : P.cocycles ρY πY 0 => (t : L [⋀^Fin 0]→ₗ[ℂ] Y) x) ha
      change f.1 (c.1 x) = 0 at h0
      rw [h0]
      change 0 = f.1 0
      rw [map_zero]
    | succ q =>
      obtain ⟨w, hw, hdw⟩ := ha
      refine ⟨liftAlternating f hf w (h q w hw), liftAlternating_mem_cochains P f hf _ hw, ?_⟩
      funext x
      apply hf
      rw [apply_chevalleyEilenbergDifferential f, compAlternatingMap_liftAlternating,
        congrFun hdw x]
      rfl
  · intro a
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    let c' := liftAlternating f hf c.1 (h q c.1 c.2.1)
    have hw : c' ∈ P.cocycles ρX πX q := by
      refine ⟨liftAlternating_mem_cochains P f hf _ c.2.1, LinearMap.mem_ker.mpr ?_⟩
      funext x
      apply hf
      have hc0 := congrFun (LinearMap.mem_ker.mp c.2.2) x
      rw [apply_chevalleyEilenbergDifferential f, compAlternatingMap_liftAlternating]
      simpa using hc0
    refine ⟨(P.coboundaries ρX πX q).mkQ ⟨c', hw⟩, ?_⟩
    change (P.coboundaries ρY πY q).mkQ ⟨f.1.compAlternatingMap c', _⟩ =
      (P.coboundaries ρY πY q).mkQ c
    apply congrArg (P.coboundaries ρY πY q).mkQ
    exact Subtype.ext (compAlternatingMap_liftAlternating f hf c.1 _)

end Lifting

section Tensor

variable {K L V X E Z : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] [Group Z]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X] [AddCommGroup E] [Module ℂ E]
  (z : Z →* K) (χ : Z →* ℂˣ)

/-- Coordinates of `V ⊗ E` with respect to a basis of `E`. -/
private def rightCoordinates {I : Type*} [DecidableEq I] (b : Module.Basis I ℂ E) (W : Type*)
    [AddCommGroup W] [Module ℂ W] : W ⊗[ℂ] E ≃ₗ[ℂ] I →₀ W :=
  (b.repr.lTensor W).trans (TensorProduct.finsuppScalarRight ℂ ℂ W I)

@[simp] private theorem rightCoordinates_tmul {I W : Type*} [DecidableEq I] [AddCommGroup W]
    [Module ℂ W]
    (b : Module.Basis I ℂ E) (w : W) (e : E) (i : I) :
    rightCoordinates b W (w ⊗ₜ e) i = b.repr e i • w := by
  simp [rightCoordinates, LinearEquiv.lTensor_tmul]

private theorem rightCoordinates_rTensor {I W W' : Type*} [DecidableEq I] [AddCommGroup W]
    [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W'] (b : Module.Basis I ℂ E) (g : W →ₗ[ℂ] W')
    (t : W ⊗[ℂ] E) (i : I) :
    rightCoordinates b W' (g.rTensor E t) i = g (rightCoordinates b W t i) := by
  induction t using TensorProduct.inductionOn with
  | tmul w e => simp
  | add s t hs ht => simp only [map_add, Finsupp.add_apply, hs, ht]

/-- If `z` acts on `E` through `χ⁻¹` and the range of `g` contains the vectors of `V` on which
`z` acts through `χ`, every vector of `V ⊗ E` fixed by `z` lies in the range of `g ⊗ 1`. -/
theorem mem_range_rTensor_of_fixed (ρ : Representation ℂ K V) (σ : Representation ℂ K E)
    (g : X →ₗ[ℂ] V) (hg : ∀ v ∈ characterVectors (ρ.comp z) χ, v ∈ LinearMap.range g)
    (hσ : ∀ a e, σ (z a) e = (↑((χ a)⁻¹) : ℂ) • e) (t : V ⊗[ℂ] E)
    (ht : ∀ a, (ρ.tprod σ) (z a) t = t) : t ∈ LinearMap.range (g.rTensor E) := by
  classical
  let b := Module.Free.chooseBasis ℂ E
  have hscalar (a : Z) (s : V ⊗[ℂ] E) :
      (ρ.tprod σ) (z a) s = (↑((χ a)⁻¹) : ℂ) • (ρ (z a)).rTensor E s := by
    induction s using TensorProduct.inductionOn with
    | tmul v e =>
      rw [Representation.tprod_apply, TensorProduct.map_tmul, hσ, LinearMap.rTensor_tmul,
        TensorProduct.tmul_smul]
    | add s t hs ht => rw [map_add, map_add, hs, ht, smul_add]
  have hw (i : _) : rightCoordinates b V t i ∈ characterVectors (ρ.comp z) χ := by
    intro a
    change ρ (z a) (rightCoordinates b V t i) = (χ a : ℂ) • rightCoordinates b V t i
    rw [← rightCoordinates_rTensor]
    have he : (ρ (z a)).rTensor E t = (χ a : ℂ) • t := by
      calc
        (ρ (z a)).rTensor E t = (χ a : ℂ) • ((↑((χ a)⁻¹) : ℂ) • (ρ (z a)).rTensor E t) := by
          rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
        _ = (χ a : ℂ) • t := by rw [← hscalar a t, ht a]
    rw [he, map_smul, Finsupp.smul_apply]
  have hr : rightCoordinates b V t ∈ Set.range (Finsupp.mapRange g g.map_zero) := by
    rw [Finsupp.range_mapRange]
    exact fun i => LinearMap.mem_range.mp (hg _ (hw i))
  obtain ⟨f, hf⟩ := hr
  refine ⟨(rightCoordinates b X).symm f, (rightCoordinates b V).injective ?_⟩
  ext i
  rw [rightCoordinates_rTensor, LinearEquiv.apply_symm_apply, ← hf, Finsupp.mapRange_apply]

variable (P : HarishChandraPair K L)
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ρX : Representation ℂ K X} {πX : L →ₗ⁅ℂ⁆ Module.End ℂ X}
  (σ : Representation ℂ K E) (τ : L →ₗ⁅ℂ⁆ Module.End ℂ E)

/-- **Passage to a central character of the first factor**: if the image of `z` acts trivially
on `L` by the adjoint action and on `E` through `χ⁻¹`, and `g : X → V` is an injective
intertwiner whose range contains the vectors of `V` on which `z` acts through `χ`, then
`g ⊗ 1` induces bijections `H^q(X ⊗ E) → H^q(V ⊗ E)`. -/
theorem cohomologyMap_tensorRight_bijective (g : coefficientIntertwiners ρX πX ρ π)
    (hginj : Function.Injective g.1)
    (hg : ∀ v ∈ characterVectors (ρ.comp z) χ, v ∈ LinearMap.range g.1)
    (had : ∀ a x, P.ad (z a) x = x) (hσ : ∀ a e, σ (z a) e = (↑((χ a)⁻¹) : ℂ) • e) (q : ℕ) :
    Function.Bijective (P.cohomologyMap (tensorRightCoefficientIntertwiners σ τ g) q) := by
  apply cohomologyMap_bijective_of_forall_mem_range
  · exact Module.Flat.rTensor_preserves_injective_linearMap (M := E) g.1 hginj
  · intro q c hc x
    refine mem_range_rTensor_of_fixed z χ ρ σ g.1 hg hσ (c x) (fun a => ?_)
    have he := hc.2 (z a) x
    simpa only [had] using he.symm

end Tensor

section Independence

variable {Z E : Type*} [CommGroup Z] [AddCommGroup E] [Module ℂ E]

/-- The character spaces of a representation of a commutative group are independent. -/
theorem iSupIndep_characterVectors (θ : Representation ℂ Z E) :
    iSupIndep fun χ : Z →* ℂˣ => characterVectors θ χ := by
  let f : Z → Module.End ℂ E := fun a => θ a
  have hcomm (i j : Z) : Commute (f j) (f i) := by
    change θ j * θ i = θ i * θ j
    rw [← map_mul, ← map_mul, mul_comm]
  have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
    (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm i j) φ)
  have hinj : Function.Injective fun χ : Z →* ℂˣ => fun a => ((χ a : ℂˣ) : ℂ) := by
    intro χ ψ hχψ
    ext a
    exact congrFun hχψ a
  refine (hind.comp hinj).mono fun χ e he => ?_
  refine (Module.End.mem_iInf_maxGenEigenspace_iff f _ e).mpr fun a => ⟨1, ?_⟩
  have hea : θ a e = (χ a : ℂ) • e := he a
  simp [f, hea]

end Independence

section Projection

variable {E ι : Type*} [AddCommGroup E] [Module ℂ E] [DecidableEq ι] {A : ι → Submodule ℂ E}

/-- The projection of an internal direct sum of submodules onto one of the summands. -/
def internalProjection (h : DirectSum.IsInternal A) (i : ι) : E →ₗ[ℂ] A i :=
  (DirectSum.component ℂ ι (fun i => A i) i).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) h).symm.toLinearMap

theorem internalProjection_of_mem (h : DirectSum.IsInternal A) {i : ι} {e : E} (he : e ∈ A i) :
    internalProjection h i e = ⟨e, he⟩ :=
  h.ofBijective_coeLinearMap_of_mem he

theorem internalProjection_of_mem_ne (h : DirectSum.IsInternal A) {i j : ι} (hij : i ≠ j)
    {e : E} (he : e ∈ A i) : internalProjection h j e = 0 :=
  h.ofBijective_coeLinearMap_of_mem_ne hij he

/-- The projection onto a summand commutes with every endomorphism preserving all summands. -/
theorem internalProjection_comp_of_mapsTo (h : DirectSum.IsInternal A) (T : E →ₗ[ℂ] E)
    (hT : ∀ j, ∀ e ∈ A j, T e ∈ A j) (i : ι) (e : E) :
    (internalProjection h i (T e) : E) = T (internalProjection h i e) := by
  have htop : e ∈ ⨆ j, A j := by
    rw [h.submodule_iSup_eq_top]
    trivial
  refine Submodule.iSup_induction A
    (motive := fun e => (internalProjection h i (T e) : E) = T (internalProjection h i e))
    htop (fun j x hx => ?_) (by simp) (fun x y hx hy => ?_)
  · by_cases hji : j = i
    · subst hji
      rw [internalProjection_of_mem h (hT j x hx), internalProjection_of_mem h hx]
    · rw [internalProjection_of_mem_ne h hji (hT j x hx), internalProjection_of_mem_ne h hji hx]
      simp
  · simp only [map_add, Submodule.coe_add, hx, hy]

/-- The projections onto the nonzero summands add up to the identity. -/
theorem sum_internalProjection (h : DirectSum.IsInternal A) [Fintype {i // A i ≠ ⊥}] (e : E) :
    ∑ s : {i // A i ≠ ⊥}, (internalProjection h s.1 e : E) = e := by
  have htop : e ∈ ⨆ j, A j := by
    rw [h.submodule_iSup_eq_top]
    trivial
  refine Submodule.iSup_induction A
    (motive := fun e => ∑ s : {i // A i ≠ ⊥}, (internalProjection h s.1 e : E) = e)
    htop (fun j x hx => ?_) (by simp) (fun x y hx hy => ?_)
  · by_cases hj : A j = ⊥
    · have hx0 : x = 0 := by
        rw [hj] at hx
        exact (Submodule.mem_bot ℂ).mp hx
      subst hx0
      simp
    · rw [Finset.sum_eq_single ⟨j, hj⟩]
      · rw [internalProjection_of_mem h hx]
      · intro s _ hs
        rw [internalProjection_of_mem_ne h (fun hjs => hs (Subtype.ext hjs.symm)) hx]
        rfl
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
  · simp only [map_add, Submodule.coe_add, Finset.sum_add_distrib, hx, hy]

end Projection

section Splitting

variable {K L V E Z ι : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] [Group Z]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E] [DecidableEq ι]
  (P : HarishChandraPair K L) {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  (σ : Representation ℂ K E) (τ : L →ₗ⁅ℂ⁆ Module.End ℂ E) (z : Z →* K)
  (hσ : ∀ a k, σ (z a) * σ k = σ k * σ (z a))
  (hτ : ∀ a x, σ (z a) * τ x = τ x * σ (z a))
  (c : ι → Z →* ℂˣ) (h : DirectSum.IsInternal fun i => characterVectors (σ.comp z) (c i))

/-- The projection of `V ⊗ E` onto `V ⊗ E_{c i}` for an internal direct sum decomposition of `E`
into character spaces, as a coefficient intertwiner. -/
def tensorCharacterProjection (i : ι) :
    coefficientIntertwiners (ρ.tprod σ) (lieTensorRepresentation π τ)
      (ρ.tprod (characterVectorsGroupAction (σ.comp z) (c i) σ hσ))
      (lieTensorRepresentation π (characterVectorsLieAction (σ.comp z) (c i) τ hτ)) :=
  ⟨(internalProjection h i).lTensor V, by
    have hK (k : K) (e : E) : internalProjection h i (σ k e) =
        characterVectorsGroupAction (σ.comp z) (c i) σ hσ k (internalProjection h i e) := by
      apply Subtype.ext
      rw [characterVectorsGroupAction_coe]
      exact internalProjection_comp_of_mapsTo h (σ k)
        (fun j _ he => mapsTo_characterVectors (σ.comp z) (c j) (fun a => hσ a k) he) i e
    have hL (x : L) (e : E) : internalProjection h i (τ x e) =
        characterVectorsLieAction (σ.comp z) (c i) τ hτ x (internalProjection h i e) := by
      apply Subtype.ext
      rw [characterVectorsLieAction_coe]
      exact internalProjection_comp_of_mapsTo h (τ x)
        (fun j _ he => mapsTo_characterVectors (σ.comp z) (c j) (fun a => hτ a x) he) i e
    refine mem_coefficientIntertwiners.mpr ⟨fun k t => ?_, fun x t => ?_⟩
    · induction t using TensorProduct.inductionOn with
      | tmul v e => simp [Representation.tprod_apply, hK]
      | add s t hs ht => simp only [map_add, hs, ht]
    · induction t using TensorProduct.inductionOn with
      | tmul v e => simp [lieTensorRepresentation_tmul, hL]
      | add s t hs ht => simp only [map_add, hs, ht]⟩

set_option maxHeartbeats 450000 in
include h in
/-- **Splitting of the coefficients into central characters**: if `E` is finite-dimensional
and is the internal direct sum of the character spaces `E_{c i}` of the central subgroup, then
the inclusions induce a bijection `⨁_i H^q(V ⊗ E_{c i}) → H^q(V ⊗ E)`. -/
theorem tensorCharacterSum_bijective [FiniteDimensional ℂ E] (q : ℕ) :
    Function.Bijective (DirectSum.toModule ℂ ι (P.tensorCohomology ρ π σ τ q)
      fun i => P.tensorCohomologyCharacterMap σ τ z (c i) hσ hτ (ρ := ρ) (π := π) q) := by
  let : Fintype {i // characterVectors (σ.comp z) (c i) ≠ ⊥} :=
    h.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  let S := {i // characterVectors (σ.comp z) (c i) ≠ ⊥}
  let ι' := fun i => tensorCharacterInclusion σ τ z (c i) hσ hτ (ρ := ρ) (π := π)
  let p := fun i => tensorCharacterProjection σ τ z hσ hτ c h i (ρ := ρ) (π := π)
  let H := fun i => P.tensorCohomology ρ π
      (characterVectorsGroupAction (σ.comp z) (c i) σ hσ)
      (characterVectorsLieAction (σ.comp z) (c i) τ hτ) q
  let Φ := DirectSum.toModule (M := H) ℂ ι (P.tensorCohomology ρ π σ τ q)
    fun i => P.cohomologyMap (ι' i) q
  let Ψ : P.tensorCohomology ρ π σ τ q →ₗ[ℂ] DirectSum ι H :=
    ∑ s : S, (DirectSum.lof ℂ ι H s.1).comp (P.cohomologyMap (p s.1) q)
  -- the projections followed by the inclusions add up to the identity
  have hid : ∑ s : S, coefficientIntertwinersComp (p s.1) (ι' s.1) =
      coefficientIntertwinersId (ρ.tprod σ) (lieTensorRepresentation π τ) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    apply TensorProduct.ext'
    intro v e
    rw [LinearMap.sum_apply]
    show ∑ s : S, v ⊗ₜ[ℂ] (internalProjection h s.1 e : E) = v ⊗ₜ[ℂ] e
    rw [← TensorProduct.tmul_sum, sum_internalProjection h e]
  -- a projection after an inclusion is the identity or zero
  have hsame (j : ι) : coefficientIntertwinersComp (ι' j) (p j) =
      coefficientIntertwinersId _ _ := by
    apply Subtype.ext
    apply TensorProduct.ext'
    intro v e
    show v ⊗ₜ[ℂ] internalProjection h j (e : E) = v ⊗ₜ[ℂ] e
    rw [internalProjection_of_mem h e.2]
  have hne (j s : ι) (hjs : j ≠ s) : coefficientIntertwinersComp (ι' j) (p s) = 0 := by
    apply Subtype.ext
    apply TensorProduct.ext'
    intro v e
    show v ⊗ₜ[ℂ] internalProjection h s (e : E) = 0
    rw [internalProjection_of_mem_ne h hjs e.2, TensorProduct.tmul_zero]
  have hbot (j : ι) (hj : characterVectors (σ.comp z) (c j) = ⊥) :
      coefficientIntertwinersId (ρ.tprod (characterVectorsGroupAction (σ.comp z) (c j) σ hσ))
        (lieTensorRepresentation π (characterVectorsLieAction (σ.comp z) (c j) τ hτ)) = 0 := by
    apply Subtype.ext
    apply TensorProduct.ext'
    intro v e
    have he : e = 0 := by
      apply Subtype.ext
      exact (Submodule.mem_bot ℂ).mp (((SetLike.ext_iff.mp hj) e.val).mp e.2)
    show v ⊗ₜ[ℂ] e = 0
    rw [he, TensorProduct.tmul_zero]
  have h1 : ∀ a, Φ (Ψ a) = a := by
    intro a
    have e1 (s : S) : P.cohomologyMap (ι' s.1) q (P.cohomologyMap (p s.1) q a) =
        P.cohomologyMapLinear q (coefficientIntertwinersComp (p s.1) (ι' s.1)) a :=
      (LinearMap.congr_fun (P.cohomologyMap_comp (p s.1) (ι' s.1) q) a).symm
    simp only [Ψ, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, Φ,
      DirectSum.toModule_lof]
    simp only [e1]
    rw [← LinearMap.sum_apply, ← map_sum, hid]
    exact LinearMap.congr_fun (P.cohomologyMap_id q) a
  have h2 : ∀ b, Ψ (Φ b) = b := by
    intro b
    induction b using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | of j b =>
      rw [← DirectSum.lof_eq_of ℂ]
      simp only [Φ, DirectSum.toModule_lof, Ψ, LinearMap.sum_apply, LinearMap.comp_apply]
      change ∑ s : S, DirectSum.lof ℂ ι H s.1
        (P.cohomologyMap (p s.1) q (P.cohomologyMap (ι' j) q b)) = DirectSum.lof ℂ ι H j b
      by_cases hj : characterVectors (σ.comp z) (c j) = ⊥
      · have hb : b = 0 := by
          have hb' := LinearMap.congr_fun (P.cohomologyMap_id q) b
          rw [hbot j hj] at hb'
          change P.cohomologyMapLinear q 0 b = b at hb'
          rw [map_zero, LinearMap.zero_apply] at hb'
          exact hb'.symm
        subst hb
        simp
      · rw [Finset.sum_eq_single (⟨j, hj⟩ : S)]
        · have hc := LinearMap.congr_fun (P.cohomologyMap_comp (ι' j) (p j) q) b
          rw [hsame j, cohomologyMap_id] at hc
          exact congrArg _ hc.symm
        · intro s _ hs
          have hc := LinearMap.congr_fun (P.cohomologyMap_comp (ι' j) (p s.1) q) b
          rw [hne j s.1 (fun hjs => hs (Subtype.ext hjs.symm))] at hc
          simp only [LinearMap.comp_apply] at hc
          rw [← hc]
          change DirectSum.lof ℂ ι H s.1 (P.cohomologyMapLinear q 0 b) = 0
          rw [map_zero, LinearMap.zero_apply, map_zero]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
  exact ⟨Function.LeftInverse.injective h2, Function.RightInverse.surjective h1⟩

end Splitting

end Langlands.Archimedean.HarishChandraPair
