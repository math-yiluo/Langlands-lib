import Langlands.Global.AdelicWeylFamilyCounting
import Langlands.Global.AdelicWeylParameterEquivalence
import Langlands.Global.AdelicSelfWeylParameters
import Langlands.Global.AdelicSymmetricFamilyDensity
import Langlands.Global.AdelicTruncatedEisensteinAsymptoticsStatement

/-! # Real and complex Weyl parameters

Elementary identities for the parameter maps `weylParameter` (on `X^*(P) ⊗ ℂ`) and
`realWeylParameter` (on `X^*(P) ⊗ ℝ`) of a Weyl conjugation:

* `weylParameter_parameterConj`: `w(λ̄) = conj(wλ)`;
* `realWeylParameter_eq_of_weylParameter_eq`: the real map is determined by the complex one
  (through `weylParameter_imaginaryParameter` and `imaginaryParameter_injective`);
* `weylParameter_id`, `realWeylParameter_id_of_rationalLevi`: the parameter maps of the
  identity of `Ω(P, P)`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme

variable {F : Type} [Field F] [NumberField F]
  {G P M Q M' : GroupScheme (Spec (CommRingCat.of F))}

omit [NumberField F] in
theorem weylParameter_parameterConj (l : M ⟶ P) (c : M' ⟶ M) (π' : Q ⟶ M')
    (lam : ComplexCharacterParameter F P) :
    weylParameter l c π' (parameterConj F P lam) =
      parameterConj F Q (weylParameter l c π' lam) := by
  induction lam using TensorProduct.inductionOn with
  | tmul r χ => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

omit [NumberField F] in
/-- The real parameter map of a Weyl conjugation is determined by the complex one. -/
theorem realWeylParameter_eq_of_weylParameter_eq {l : M ⟶ P} {c₁ c₂ : M' ⟶ M}
    {π₁ π₂ : Q ⟶ M'} (h : weylParameter l c₁ π₁ = weylParameter l c₂ π₂) :
    realWeylParameter l c₁ π₁ = realWeylParameter l c₂ π₂ := by
  refine LinearMap.ext fun x => ?_
  apply imaginaryParameter_injective (F := F) (P := Q)
  rw [← weylParameter_imaginaryParameter, ← weylParameter_imaginaryParameter, h]

omit [NumberField F] in
/-- The identity element of `Ω(P, P)`: for a rational Levi `l` with retraction `π`, the parameter
map of `c = 𝟙 M` is the identity. -/
theorem weylParameter_id {l : M ⟶ P} (hl : IsRationalLeviSubgroup l) {π : P ⟶ M}
    (hlπ : l ≫ π = 𝟙 M) : weylParameter (F := F) l (𝟙 M) π = LinearMap.id := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s χ
  simp only [weylParameter_tmul, LinearMap.id_apply]
  congr 1
  apply hl.characterRestrict_bijective.1
  simp only [← AddMonoidHom.comp_apply, ← characterRestrict_comp]
  rw [Category.id_comp, reassoc_of% hlπ]

omit [NumberField F] in
theorem realWeylParameter_id_of_rationalLevi {l : M ⟶ P}
    (hl : IsRationalLeviSubgroup l) {π : P ⟶ M}
    (hlπ : l ≫ π = 𝟙 M) : realWeylParameter (F := F) l (𝟙 M) π = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  apply imaginaryParameter_injective (F := F) (P := P)
  rw [← weylParameter_imaginaryParameter, weylParameter_id hl hlπ]
  rfl

omit [NumberField F] in
/-- The complex parameter map of a Weyl conjugation is determined by the real one: the
parameters `iμ`, `μ` real, span the complex parameters over `ℂ`. -/
theorem weylParameter_eq_of_realWeylParameter_eq {l : M ⟶ P} {c₁ c₂ : M' ⟶ M}
    {π₁ π₂ : Q ⟶ M'} (h : realWeylParameter l c₁ π₁ = realWeylParameter l c₂ π₂) :
    weylParameter l c₁ π₁ = weylParameter l c₂ π₂ := by
  refine TensorProduct.AlgebraTensorModule.ext fun s χ => ?_
  have hs : s ⊗ₜ[ℤ] χ = (-Complex.I * s) • imaginaryParameter F P (1 ⊗ₜ[ℤ] χ) := by
    simp only [imaginaryParameter, AlgebraTensorModule.map_tmul, LinearMap.toSpanSingleton_apply,
      one_smul, LinearMap.id_apply, TensorProduct.smul_tmul', smul_eq_mul]
    congr 1
    linear_combination s * Complex.I_sq
  rw [hs, map_smul, map_smul, weylParameter_imaginaryParameter, weylParameter_imaginaryParameter,
    h]

section Inverse

variable {N N' : GroupScheme (Spec (CommRingCat.of F))}

omit [NumberField F] in
/-- A composition identity `w₂ ∘ w₁ = 1` of complex parameter maps gives the same identity for
the real parameter maps. -/
theorem realWeylParameter_comp_eq_id {l₁ : M ⟶ P} {c₁ : M' ⟶ M} {π₁ : Q ⟶ M'}
    {l₂ : N ⟶ Q} {c₂ : N' ⟶ N} {π₂ : P ⟶ N'}
    (h : (weylParameter l₂ c₂ π₂).comp (weylParameter l₁ c₁ π₁) = LinearMap.id) :
    (realWeylParameter l₂ c₂ π₂).comp (realWeylParameter l₁ c₁ π₁) = LinearMap.id := by
  refine LinearMap.ext fun x => imaginaryParameter_injective P ?_
  rw [LinearMap.comp_apply, ← weylParameter_imaginaryParameter,
    ← weylParameter_imaginaryParameter, ← LinearMap.comp_apply (weylParameter l₂ c₂ π₂), h]
  rfl

omit [NumberField F] in
/-- **Inverse parameter maps.** For a Weyl conjugation `w M w⁻¹ = M'` between rational Levi
subgroups with retractions, the inverse conjugation gives a two-sided inverse of the parameter
map. -/
theorem IsWeylConjugation.exists_weylParameter_inverse {p : P ⟶ G} {l : M ⟶ P} {q : Q ⟶ G}
    {l' : M' ⟶ Q} {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M}
    (h : IsWeylConjugation p l q l' w c) (hl : IsRationalLeviSubgroup l)
    (hl' : IsRationalLeviSubgroup l') {π : P ⟶ M} (hπ : l ≫ π = 𝟙 M) {π' : Q ⟶ M'}
    (hπ' : l' ≫ π' = 𝟙 M') :
    ∃ c' : M ⟶ M', IsWeylConjugation q l' p l w⁻¹ c' ∧
      (weylParameter l' c' π).comp (weylParameter l c π') = LinearMap.id ∧
      (weylParameter l c π').comp (weylParameter l' c' π) = LinearMap.id := by
  obtain ⟨c', hc', h1, h2⟩ := h.exists_symm
  refine ⟨c', hc', ?_, ?_⟩
  · rw [weylParameter_comp l c π' l' c' π hπ', h2, weylParameter_id hl hπ]
  · rw [weylParameter_comp l' c' π l c π' hπ, h1, weylParameter_id hl' hπ']

omit [NumberField F] in
/-- Real Weyl parameter transport is a linear equivalence. -/
theorem IsWeylConjugation.exists_realWeylParameter_linearEquiv
    {p : P ⟶ G} {l : M ⟶ P} {q : Q ⟶ G} {l' : M' ⟶ Q}
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M}
    (h : IsWeylConjugation p l q l' w c) (hl : IsRationalLeviSubgroup l)
    (hl' : IsRationalLeviSubgroup l') {π : P ⟶ M} (hπ : l ≫ π = 𝟙 M)
    {π' : Q ⟶ M'} (hπ' : l' ≫ π' = 𝟙 M') :
    ∃ σ : RealCharacterParameter F P ≃ₗ[ℝ] RealCharacterParameter F Q,
      σ.toLinearMap = realWeylParameter l c π' := by
  obtain ⟨c', -, h₁, h₂⟩ := h.exists_weylParameter_inverse hl hl' hπ hπ'
  exact ⟨LinearEquiv.ofLinearMap (realWeylParameter l c π') (realWeylParameter l' c' π)
    (realWeylParameter_comp_eq_id h₂)
    (realWeylParameter_comp_eq_id h₁), rfl⟩

end Inverse

/-- **Matching two Weyl sets through a third.** Let `f tw` (`tw ∈ Ω`) and `g t'` (`t' ∈ Ω'`) be
injectively indexed families of linear maps `A → B` and `B → C`, the `f tw` surjective and the
`g t'` injective, and let `x : A → C`. If every `f tw` has some `g t'` with `g t' ∘ f tw = x`
and every `g t'` has some `f tw` with this property, then `tw ↦ t'` is a bijection `Ω ≃ Ω'`. -/
theorem exists_equiv_comp_eq {A B C : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [AddCommMonoid C] [Module ℂ A] [Module ℂ B] [Module ℂ C] {Ω Ω' : Type*}
    (f : Ω → A →ₗ[ℂ] B) (g : Ω' → B →ₗ[ℂ] C) (x : A →ₗ[ℂ] C) (hf : Function.Injective f)
    (hg : Function.Injective g) (hfs : ∀ tw, Function.Surjective (f tw))
    (hgi : ∀ t', Function.Injective (g t')) (h1 : ∀ tw, ∃ t', (g t').comp (f tw) = x)
    (h2 : ∀ t', ∃ tw, (g t').comp (f tw) = x) :
    ∃ e : Ω ≃ Ω', ∀ tw, (g (e tw)).comp (f tw) = x := by
  choose φ hφ using h1
  have hinj : Function.Injective φ := by
    intro a b hab
    apply hf
    refine LinearMap.ext fun y => hgi (φ a) ?_
    have ha := LinearMap.congr_fun (hφ a) y
    have hb := LinearMap.congr_fun (hφ b) y
    simp only [LinearMap.comp_apply] at ha hb
    rw [ha, hab, hb]
  have hsurj : Function.Surjective φ := by
    intro t'
    obtain ⟨tw, htw⟩ := h2 t'
    refine ⟨tw, hg (LinearMap.ext fun z => ?_)⟩
    obtain ⟨y, rfl⟩ := hfs tw z
    have ha := LinearMap.congr_fun (hφ tw) y
    have hb := LinearMap.congr_fun htw y
    simp only [LinearMap.comp_apply] at ha hb
    rw [ha, hb]
  exact ⟨Equiv.ofBijective φ ⟨hinj, hsurj⟩, hφ⟩

section Matching

variable {Pa Pb Px Ma Mb Mx : GroupScheme (Spec (CommRingCat.of F))}
  {pa : Pa ⟶ G} {la : Ma ⟶ Pa} {πa : Pa ⟶ Ma}
  {pb : Pb ⟶ G} {lb : Mb ⟶ Pb} {πb : Pb ⟶ Mb}
  {px : Px ⟶ G} {lx : Mx ⟶ Px} {πx : Px ⟶ Mx}

omit [NumberField F] in
/-- Compose the second Weyl transport with the inverse of the first, giving the relative
transport between two conjugates of a Levi subgroup. -/
theorem IsWeylConjugation.exists_parameter_transition
    {wb wx : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X}
    {cb : Mb ⟶ Ma} {cx : Mx ⟶ Ma}
    (hb : IsWeylConjugation pa la pb lb wb cb) (hx : IsWeylConjugation pa la px lx wx cx)
    (hla : IsRationalLeviSubgroup la) (hlb : IsRationalLeviSubgroup lb)
    (hπa : la ≫ πa = 𝟙 Ma) (hπb : lb ≫ πb = 𝟙 Mb) :
    ∃ cs : Mx ⟶ Mb, IsWeylConjugation pb lb px lx (wx * wb⁻¹) cs ∧
      (weylParameter lb cs πx).comp (weylParameter la cb πb) = weylParameter la cx πx := by
  obtain ⟨ci, hi, hc, -⟩ := hb.exists_weylParameter_inverse hla hlb hπa hπb
  refine ⟨cx ≫ ci, hx.trans hi, ?_⟩
  rw [← weylParameter_comp_of_retraction hπa cx πx ci, LinearMap.comp_assoc, hc,
    LinearMap.comp_id]

omit [NumberField F] in
/-- A composition identity of complex parameter maps gives the same identity for the real
parameter maps. -/
theorem realWeylParameter_comp_eq {c₁ : Mb ⟶ Ma} {c₂ : Mx ⟶ Mb} {c₃ : Mx ⟶ Ma}
    (h : (weylParameter lb c₂ πx).comp (weylParameter la c₁ πb) = weylParameter la c₃ πx) :
    (realWeylParameter lb c₂ πx).comp (realWeylParameter la c₁ πb) =
      realWeylParameter la c₃ πx := by
  refine LinearMap.ext fun y => imaginaryParameter_injective Px ?_
  rw [LinearMap.comp_apply, ← weylParameter_imaginaryParameter,
    ← weylParameter_imaginaryParameter, ← LinearMap.comp_apply (weylParameter lb c₂ πx), h,
    weylParameter_imaginaryParameter]

omit [NumberField F] in
/-- **Matching `Ω(Pa, Pb)` with `Ω(Pb, Px)` through an element of `Ω(Pa, Px)`.** Let the
`(w tw, cw tw)`, `tw ∈ Ω`, represent `Ω(Pa, Pb)` and the `(w' t', cw' t')`, `t' ∈ Ω'`, represent
`Ω(Pb, Px)` (injectively and surjectively on parameter maps), for rational Levi subgroups with
retractions, and let `x ∈ Ω(Pa, Px)`. Then `tw ↦ t'` with `t' ∘ tw = x` on parameters is a
bijection `Ω ≃ Ω'`. -/
theorem exists_equiv_weylParameter_comp_eq (hla : IsRationalLeviSubgroup la)
    (hlb : IsRationalLeviSubgroup lb) (hlx : IsRationalLeviSubgroup lx) (hπa : la ≫ πa = 𝟙 Ma)
    (hπb : lb ≫ πb = 𝟙 Mb) (hπx : lx ≫ πx = 𝟙 Mx)
    {Ω : Type*} (w : Ω → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)) (cw : Ω → (Mb ⟶ Ma))
    (hcw : ∀ tw, IsWeylConjugation pa la pb lb (w tw) (cw tw))
    (hinj : Function.Injective fun tw => weylParameter la (cw tw) πb)
    (hsurj : ∀ σ ∈ weylParameterSet pa la pb lb πb, ∃ tw, weylParameter la (cw tw) πb = σ)
    {Ω' : Type*} (w' : Ω' → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
    (cw' : Ω' → (Mx ⟶ Mb)) (hcw' : ∀ t', IsWeylConjugation pb lb px lx (w' t') (cw' t'))
    (hinj' : Function.Injective fun t' => weylParameter lb (cw' t') πx)
    (hsurj' : ∀ σ ∈ weylParameterSet pb lb px lx πx, ∃ t', weylParameter lb (cw' t') πx = σ)
    {x : ComplexCharacterParameter F Pa →ₗ[ℂ] ComplexCharacterParameter F Px}
    (hx : x ∈ weylParameterSet pa la px lx πx) :
    ∃ e : Ω ≃ Ω', ∀ tw,
      (weylParameter lb (cw' (e tw)) πx).comp (weylParameter la (cw tw) πb) = x := by
  have hinv := fun tw => (hcw tw).exists_weylParameter_inverse hla hlb hπa hπb
  have hinv' := fun t' => (hcw' t').exists_weylParameter_inverse hlb hlx hπb hπx
  refine exists_equiv_comp_eq (fun tw => weylParameter la (cw tw) πb)
    (fun t' => weylParameter lb (cw' t') πx) x hinj hinj' (fun tw => ?_) (fun t' => ?_)
    (fun tw => ?_) (fun t' => ?_)
  · obtain ⟨c', -, -, h2⟩ := hinv tw
    intro z
    exact ⟨weylParameter lb c' πa z, by
      rw [← LinearMap.comp_apply (weylParameter la (cw tw) πb), h2, LinearMap.id_apply]⟩
  · obtain ⟨c', -, h1, -⟩ := hinv' t'
    intro y z hyz
    have := congrArg (weylParameter lx c' πb) hyz
    rwa [← LinearMap.comp_apply (weylParameter lx c' πb),
      ← LinearMap.comp_apply (weylParameter lx c' πb), h1] at this
  · obtain ⟨c', hc', h1, -⟩ := hinv tw
    obtain ⟨t', ht'⟩ := hsurj' _ (comp_mem_weylParameterSet_right hc' hπa hx)
    refine ⟨t', ?_⟩
    rw [ht', LinearMap.comp_assoc, h1, LinearMap.comp_id]
  · obtain ⟨c', hc', -, h2⟩ := hinv' t'
    obtain ⟨tw, htw⟩ := hsurj _ (comp_mem_weylParameterSet_left hc' hπx hx)
    refine ⟨tw, ?_⟩
    rw [htw, ← LinearMap.comp_assoc, h2, LinearMap.id_comp]

end Matching

end Langlands.Global.AdelicGroupPoints
