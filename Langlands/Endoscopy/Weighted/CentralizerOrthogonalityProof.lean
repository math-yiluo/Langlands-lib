import Langlands.Endoscopy.Weighted.CentralizerArrangementInputs
import Langlands.GroupScheme.Rational.SplitTorusFppfImage
import Langlands.GroupScheme.Rational.MaximalSplitTorusExtension
import Langlands.GroupScheme.Rational.SmoothMaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Rational.RelativeCharacterRootComplementProof
import Langlands.GroupScheme.Rational.RelativeWeylRootKernel
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.WallCharacterSum
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.Geometry.Building.RealTorusDuality
import Langlands.GroupScheme.Rational.LanglandsInvariantForm
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Orthogonality of the extended form on the connected centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.RealTorusSpace Langlands.AlgebraicGeometry.PointTopology

universe u v w

namespace CentralizerOrthogonality

/-! ### Linear algebra -/

/-- A pure tensor `r ⊗ a` is the multiple `r • (1 ⊗ a)`. -/
theorem tmul_eq_smul_one_tmul {X : Type*} [AddCommGroup X] (r : ℝ) (a : X) :
    r ⊗ₜ[ℤ] a = r • ((1 : ℝ) ⊗ₜ[ℤ] a) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Two symmetric real bilinear forms on `ℝ ⊗ X` with the same values `β(1 ⊗ a, 1 ⊗ a)` for all
`a ∈ X` are equal (polarization). -/
theorem bilinForm_eq_of_diag {X : Type*} [AddCommGroup X]
    {β β' : LinearMap.BilinForm ℝ (ℝ ⊗[ℤ] X)} (hβ : β.IsSymm) (hβ' : β'.IsSymm)
    (h : ∀ a : X, β ((1 : ℝ) ⊗ₜ[ℤ] a) ((1 : ℝ) ⊗ₜ[ℤ] a) =
      β' ((1 : ℝ) ⊗ₜ[ℤ] a) ((1 : ℝ) ⊗ₜ[ℤ] a)) : β = β' := by
  have hpol (B : LinearMap.BilinForm ℝ (ℝ ⊗[ℤ] X)) (hB : B.IsSymm) (a b : X) :
      2 * B ((1 : ℝ) ⊗ₜ[ℤ] a) ((1 : ℝ) ⊗ₜ[ℤ] b) =
        B ((1 : ℝ) ⊗ₜ[ℤ] (a + b)) ((1 : ℝ) ⊗ₜ[ℤ] (a + b)) -
          B ((1 : ℝ) ⊗ₜ[ℤ] a) ((1 : ℝ) ⊗ₜ[ℤ] a) - B ((1 : ℝ) ⊗ₜ[ℤ] b) ((1 : ℝ) ⊗ₜ[ℤ] b) := by
    simp only [tmul_add, map_add, LinearMap.add_apply]
    rw [hB.eq ((1 : ℝ) ⊗ₜ[ℤ] b) ((1 : ℝ) ⊗ₜ[ℤ] a)]
    ring
  have hab (a b : X) : β ((1 : ℝ) ⊗ₜ[ℤ] a) ((1 : ℝ) ⊗ₜ[ℤ] b) =
      β' ((1 : ℝ) ⊗ₜ[ℤ] a) ((1 : ℝ) ⊗ₜ[ℤ] b) := by
    have h2 := hpol β hβ a b
    rw [h, h a, h b, ← hpol β' hβ' a b] at h2
    linarith
  refine TensorProduct.AlgebraTensorModule.ext fun r a => ?_
  refine TensorProduct.AlgebraTensorModule.ext fun s b => ?_
  rw [tmul_eq_smul_one_tmul r a, tmul_eq_smul_one_tmul s b]
  simp only [map_smul, LinearMap.smul_apply, hab]

/-- A vector fixed by a finite group of real linear automorphisms is zero when it lies in the
span of vectors each of which is negated by some group element. -/
theorem eq_zero_of_fixed_of_mem_span_negated_real
    {W E : Type*} [Group W] [Fintype W] [AddCommGroup E] [Module ℝ E]
    (ρ : W →* (E ≃ₗ[ℝ] E)) {R : Set E}
    (hR : ∀ r ∈ R, ∃ w, ρ w r = -r)
    {x : E} (hx : x ∈ Submodule.span ℝ R) (hfix : ∀ w, ρ w x = x) : x = 0 := by
  classical
  let S : E →ₗ[ℝ] E := ∑ w : W, (ρ w : E →ₗ[ℝ] E)
  have hS (v : E) : S v = ∑ w : W, ρ w v := by
    simp only [S, LinearMap.sum_apply, LinearEquiv.coe_coe]
  have hSinv (s : W) (v : E) : S (ρ s v) = S v := by
    rw [hS, hS]
    simp_rw [← LinearEquiv.mul_apply, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulRight s) _ _ (fun _ => rfl)
  have hker : Submodule.span ℝ R ≤ LinearMap.ker S := by
    rw [Submodule.span_le]
    intro r hr
    obtain ⟨s, hs⟩ := hR r hr
    have h := hSinv s r
    rw [hs, map_neg] at h
    change S r = 0
    have h2 : (2 : ℝ) • S r = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hSx : S x = (Fintype.card W : ℝ) • x := by
    rw [hS, Nat.cast_smul_eq_nsmul]
    simp only [hfix, Finset.sum_const, Finset.card_univ]
  have h0 : (Fintype.card W : ℝ) • x = 0 := by
    rw [← hSx]
    exact hker hx
  exact (smul_eq_zero.mp h0).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

/-! ### Group-scheme cancellations -/

/-- Homomorphisms of group schemes agreeing after a monomorphism are equal. -/
theorem cancel_of_mono {S : Scheme.{u}} {A B C : GroupScheme S} (j : B ⟶ C) [Mono j.hom.hom]
    {x y : A ⟶ B} (h : x ≫ j = y ≫ j) : x = y := by
  have h' := congrArg (fun f => f.hom.hom) h
  simp only [Grp.comp_hom_hom] at h'
  apply Grp.hom_ext
  exact (cancel_mono _).1 h'

/-- Homomorphisms of commutative group schemes agreeing after a homomorphism whose underlying
morphism of schemes is a monomorphism are equal. -/
theorem groupHom_cancel {S : Scheme.{u}} {A T : CommGroupScheme S} {H : GroupScheme S}
    (j : T.toGrp ⟶ H) [Mono j.hom.hom.left] {x y : A ⟶ T}
    (h : CommGroupScheme.groupHom x ≫ j = CommGroupScheme.groupHom y ≫ j) : x = y := by
  have h' := congrArg (fun f => f.hom.hom.left) h
  simp only [Grp.comp_hom_hom, Over.comp_left] at h'
  have h'' := (cancel_mono _).1 h'
  change Additive.ofMul (CommGroupScheme.groupHom x) = Additive.ofMul (CommGroupScheme.groupHom y)
  congr 1
  apply Grp.hom_ext
  exact Over.OverMorphism.ext h''

/-! ### Invariance on a split torus -/

variable {k : Type u} [Field k]

/-- If `β` is symmetric with `β(1 ⊗ a, 1 ⊗ a) = q a` for every cocharacter `a`, and an
automorphism `σ` of `T` preserves `q`, then the real cocharacter action of `σ` preserves `β`. -/
theorem bilinForm_aut_invariant {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {β : LinearMap.BilinForm ℝ (V T)} (hβ : β.IsSymm) (q : cocharacterLattice T → ℝ)
    (hq : ∀ a, β ((1 : ℝ) ⊗ₜ[ℤ] a) ((1 : ℝ) ⊗ₜ[ℤ] a) = q a) (σ : T ≅ T)
    (hσ : ∀ a, q (a ≫ σ.hom) = q a) (x x' : V T) :
    β (cocharacterRealAut σ x) (cocharacterRealAut σ x') = β x x' := by
  let e : V T →ₗ[ℝ] V T := (cocharacterRealAut σ).toLinearMap
  have h : β.compl₁₂ e e = β := by
    refine bilinForm_eq_of_diag ⟨fun x y => hβ.eq (e x) (e y)⟩ hβ fun a => ?_
    change β (cocharacterRealAut σ ((1 : ℝ) ⊗ₜ[ℤ] a))
      (cocharacterRealAut σ ((1 : ℝ) ⊗ₜ[ℤ] a)) = _
    rw [cocharacterRealAut_tmul, hq, hq, hσ]
  exact congrArg (fun B : LinearMap.BilinForm ℝ (V T) => B x x') h

/-- The character vector `y` representing `β(·, 1 ⊗ μ)` under the perfect pairing is fixed by
every automorphism of `T` that preserves `β` and fixes `μ`. -/
theorem characterRealAut_eq_self {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hT : IsSplitTorus T.toGrp) {β : LinearMap.BilinForm ℝ (V T)} {mu : cocharacterLattice T}
    {y : Vstar T} (hy : ∀ v, pair T y v = β v ((1 : ℝ) ⊗ₜ[ℤ] mu)) (σ : T ≅ T)
    (hβ : ∀ x x', β (cocharacterRealAut σ x) (cocharacterRealAut σ x') = β x x')
    (hmu : mu ≫ σ.hom = mu) : characterRealAut σ y = y := by
  have := isPerfPair_of_isSplitTorus hT
  apply (LinearMap.IsPerfPair.bijective_left (pair T)).injective
  refine LinearMap.ext fun v => ?_
  obtain ⟨v', rfl⟩ := (cocharacterRealAut σ).surjective v
  have h1 : cocharacterRealAut σ ((1 : ℝ) ⊗ₜ[ℤ] mu) = (1 : ℝ) ⊗ₜ[ℤ] mu := by
    rw [cocharacterRealAut_tmul, hmu]
  rw [pair_aut, hy, hy]
  conv_rhs => rw [← h1]
  exact (hβ v' _).symm

/-- A character vector of a maximal split torus fixed by the normalizer lies in the real span of
the restrictions of the rational characters of the connected reductive group. -/
theorem mem_range_restrict {M : GroupScheme (Spec (CommRingCat.of k))}
    (hM : IsConnectedReductive M) {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (iT : T.toGrp ⟶ M) (hT : IsMaximalSplitTorus iT) (y : Vstar T)
    (hy : ∀ n : normalizerPoints iT, characterRealAut (normalizingAut iT n) y = y) :
    y ∈ LinearMap.range (rationalCharacterRestrictReal iT) := by
  have := hM.isAffineHom
  have : Mono iT.hom.hom.left := hT.isSplitSubtorus.mono
  have : Finite (relativeWeylGroup iT) := hM.finite_relativeWeylGroup iT hT
  let _ : Fintype (relativeWeylGroup iT) := Fintype.ofFinite _
  have hfix : ∀ w, relativeWeylFullRealAction iT w y = y := by
    intro w
    refine Quotient.inductionOn w fun n => ?_
    exact hy n
  have htop := (relativeCharacterRootComplement k M hM T iT hT).2.sup_eq_top
  have hy' : y ∈ relativeRootSpanReal iT ⊔ LinearMap.range (rationalCharacterRestrictReal iT) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨r, hr, c, hc, hrc⟩ := Submodule.mem_sup.1 hy'
  have hr0 : r = 0 := by
    refine eq_zero_of_fixed_of_mem_span_negated_real (relativeWeylFullRealAction iT)
      (R := (fun α : characterLattice T => (1 : ℝ) ⊗ₜ[ℤ] α) '' relativeRoots iT) ?_ hr ?_
    · rintro _ ⟨α, hα, rfl⟩
      obtain ⟨n, hn⟩ := hM.exists_weylAction_eq_neg iT hT α hα
      refine ⟨QuotientGroup.mk n, ?_⟩
      rw [relativeWeylFullRealAction_tmul, relativeWeylLatticeAction_mk, hn, tmul_neg]
    · intro w
      obtain ⟨c', rfl⟩ := hc
      rw [eq_sub_of_add_eq hrc, map_sub, hfix, relativeWeylFullRealAction_restrictionRange]
  rw [← hrc, hr0, zero_add]
  exact hc

/-- **Orthogonality on a maximal split torus.** Let `iT : T → M` be a maximal split torus of a
connected reductive group `M ⊆ G`, let `β` be a symmetric bilinear form on `ℝ ⊗ X_*(T)` whose
diagonal values are those of a function `Q` on the cocharacters of `G` invariant under
conjugation by `G(k)` and under `δ`, where `δ` restricts to `δM` on `M`. A cocharacter `μ` of
`T` that is central in `M` and fixed by `δM` is `β`-orthogonal to every `ν` killed by the
restrictions of the `δM`-fixed characters of `M`. -/
theorem orthogonal_of_fixedCharacters {G M : GroupScheme (Spec (CommRingCat.of k))}
    (hM : IsConnectedReductive M) (m : M ⟶ G) [Mono m.hom.hom] (δ : G ⟶ G) (δM : M ≅ M)
    (hpres : m ≫ δ = δM.hom ≫ m)
    (Q : ((Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) → ℝ)
    (hconj : ∀ (g : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X)
      (c : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G), Q (c ≫ (G.innerIso g).hom) = Q c)
    (hδ : ∀ c : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G, Q (c ≫ δ) = Q c)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (iT : T.toGrp ⟶ M)
    (hT : IsMaximalSplitTorus iT) {β : LinearMap.BilinForm ℝ (V T)} (hβ : β.IsSymm)
    (hβQ : ∀ a : cocharacterLattice T,
      β ((1 : ℝ) ⊗ₜ[ℤ] a) ((1 : ℝ) ⊗ₜ[ℤ] a) = Q (CommGroupScheme.groupHom a ≫ iT ≫ m))
    (mu : cocharacterLattice T)
    (hmuc : ∀ n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ M.X,
      CommGroupScheme.groupHom mu ≫ iT ≫ (M.innerIso n).hom = CommGroupScheme.groupHom mu ≫ iT)
    (hmuδ : CommGroupScheme.groupHom mu ≫ iT ≫ δM.hom = CommGroupScheme.groupHom mu ≫ iT)
    (ν : V T)
    (hν : ∀ χ : rationalCharacters M, characterRestrict δM.hom χ = χ →
      pair T ((1 : ℝ) ⊗ₜ[ℤ] characterRestrict iT χ) ν = 0) :
    β ν ((1 : ℝ) ⊗ₜ[ℤ] mu) = 0 := by
  have : IsAffineHom M.X.hom := hM.isAffineHom
  have : Smooth M.X.hom := hM.smooth
  have : ConnectedSpace M.X.left := hM.connectedSpace
  have hTs : IsSplitTorus T.toGrp := hT.isSplitSubtorus.1
  have : Mono iT.hom.hom.left := hT.isSplitSubtorus.mono
  let q : cocharacterLattice T → ℝ := fun a => Q (CommGroupScheme.groupHom a ≫ iT ≫ m)
  -- conjugation and `δM` do not change the values of `Q` through `m`
  have hQM (n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ M.X)
      (c : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ M) :
      Q (c ≫ (M.innerIso n).hom ≫ m) = Q (c ≫ m) := by
    rw [innerIso_hom_comp, ← Category.assoc, hconj]
  have hQδM (c : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ M) :
      Q (c ≫ δM.hom ≫ m) = Q (c ≫ m) := by
    rw [← hpres, ← Category.assoc, hδ]
  -- the character vector representing `β(·, 1 ⊗ μ)`
  have := isPerfPair_of_isSplitTorus hTs
  obtain ⟨y, hy0⟩ :=
    (LinearMap.IsPerfPair.bijective_left (pair T)).2 (β.flip ((1 : ℝ) ⊗ₜ[ℤ] mu))
  have hy : ∀ v, pair T y v = β v ((1 : ℝ) ⊗ₜ[ℤ] mu) := fun v => by
    rw [hy0]
    rfl
  -- invariance under the normalizer of `T` in `M`
  have hW : ∀ n : normalizerPoints iT, characterRealAut (normalizingAut iT n) y = y := by
    intro n
    have hn := isNormalizingPoint_normalizingAut iT n
    refine characterRealAut_eq_self hTs hy _
      (bilinForm_aut_invariant hβ q hβQ _ fun a => ?_) ?_
    · change Q ((CommGroupScheme.groupHom a ≫
        CommGroupScheme.groupHom (normalizingAut iT n).hom) ≫ iT ≫ m) = Q _
      rw [Category.assoc, ← Category.assoc _ iT m, ← hn, Category.assoc,
        ← Category.assoc (CommGroupScheme.groupHom a) iT, hQM, Category.assoc]
    · apply groupHom_cancel iT
      change (CommGroupScheme.groupHom mu ≫
        CommGroupScheme.groupHom (normalizingAut iT n).hom) ≫ iT = _
      rw [Category.assoc, ← hn, hmuc]
  obtain ⟨c, hc⟩ := mem_range_restrict hM iT hT y hW
  -- the automorphism of `T` induced by `δM` up to conjugation
  have hTδ : IsMaximalSplitTorus (iT ≫ δM.hom) := hT.comp_iso δM
  have : Mono (iT ≫ δM.hom).hom.hom.left := hTδ.isSplitSubtorus.mono
  obtain ⟨g₀, e₀, he₀⟩ := smoothMaximalSplitTorusConjugacy k M T T iT (iT ≫ δM.hom) hT hTδ
  let e : T ≅ T :=
    { hom := Additive.ofMul e₀.hom
      inv := Additive.ofMul e₀.inv
      hom_inv_id := congrArg Additive.ofMul e₀.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e₀.inv_hom_id }
  have hyθ : characterRealAut e y = y := by
    refine characterRealAut_eq_self hTs hy e
      (bilinForm_aut_invariant hβ q hβQ e fun a => ?_) ?_
    · change Q ((CommGroupScheme.groupHom a ≫ e₀.hom) ≫ iT ≫ m) = Q _
      have h1 := hQδM ((CommGroupScheme.groupHom a ≫ e₀.hom) ≫ iT)
      have h2 : e₀.hom ≫ iT ≫ δM.hom ≫ m = iT ≫ (M.innerIso g₀).hom ≫ m := by
        rw [← Category.assoc iT, ← Category.assoc e₀.hom, ← he₀, Category.assoc]
      have h3 := hQM g₀ (CommGroupScheme.groupHom a ≫ iT)
      simp only [Category.assoc] at h1 h3 ⊢
      rw [← h1, h2, h3]
    · apply groupHom_cancel (iT ≫ δM.hom)
      change (CommGroupScheme.groupHom mu ≫ e₀.hom) ≫ iT ≫ δM.hom = _
      rw [Category.assoc, ← he₀, hmuc, hmuδ]
  -- the character `c` is fixed by `δM`
  have hθres : ∀ c' : ℝ ⊗[ℤ] rationalCharacters M,
      rationalCharacterRestrictReal iT (rationalCharacterRestrictReal δM.hom c') =
        characterRealAut e (rationalCharacterRestrictReal iT c') := by
    intro c'
    induction c' using TensorProduct.inductionOn with
    | tmul r χ =>
      rw [rationalCharacterRestrictReal_tmul, rationalCharacterRestrictReal_tmul,
        rationalCharacterRestrictReal_tmul, characterRealAut_tmul]
      congr 1
      change Additive.ofMul (iT ≫ δM.hom ≫ Additive.toMul χ) =
        Additive.ofMul (e₀.inv ≫ iT ≫ Additive.toMul χ)
      congr 1
      have hδT : iT ≫ δM.hom = e₀.inv ≫ iT ≫ (M.innerIso g₀).hom := by
        rw [he₀, Iso.inv_hom_id_assoc]
      rw [← Category.assoc iT δM.hom, hδT]
      simp only [Category.assoc, rationalCharacters.comp_innerIso_hom]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hinj : Function.Injective (rationalCharacterRestrictReal iT) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ)
      (characterRestrict iT).toIntLinearMap (WallCharacterSum.characterRestrict_injective hM hT)
  have hθc : rationalCharacterRestrictReal δM.hom c = c :=
    hinj (by rw [hθres, hc, hyθ])
  -- the `δM`-fixed vectors of `ℝ ⊗ X^*(M)` are spanned by `δM`-fixed characters
  let θℤ : rationalCharacters M →ₗ[ℤ] rationalCharacters M :=
    (characterRestrict δM.hom).toIntLinearMap
  have hex := Module.Flat.lTensor_exact ℝ (LinearMap.exact_subtype_ker_map (θℤ - LinearMap.id))
  have hc0 : (θℤ - LinearMap.id).lTensor ℝ c = 0 := by
    rw [LinearMap.lTensor_sub, LinearMap.lTensor_id, LinearMap.sub_apply, LinearMap.id_apply,
      sub_eq_zero]
    exact hθc
  obtain ⟨z, hz⟩ := (hex c).1 hc0
  have hz0 : ∀ z : ℝ ⊗[ℤ] LinearMap.ker (θℤ - LinearMap.id),
      pair T (rationalCharacterRestrictReal iT
        ((LinearMap.ker (θℤ - LinearMap.id)).subtype.lTensor ℝ z)) ν = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul r χ =>
      have hχ : characterRestrict δM.hom χ.1 = χ.1 := by
        have h := χ.2
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h
        exact h
      rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, rationalCharacterRestrictReal_tmul,
        tmul_eq_smul_one_tmul, map_smul, LinearMap.smul_apply, hν _ hχ, smul_zero]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
  rw [← hy, ← hc, ← hz]
  exact hz0 z

end CentralizerOrthogonality

attribute [local instance] twistedHeightTopology

open CentralizerOrthogonality in
/-- **Orthogonality of the extended form** (Waldspurger §4.3, p. 143): proof of
`CentralizerOrthogonalityStatement`. -/
theorem centralizerOrthogonality : CentralizerOrthogonalityStatement.{u, v, w} := by
  intro F _ _ _ _ G M _ _ X B U m T H _ _ i j P C L Q hconj hδ hform A₀' A₀ i' i₀ L' L₀ g hg
    ν hν ν'
  have : CharZero F := T.charZero
  have hM : IsConnectedReductive M :=
    IsConnectedReductive.of_iso T.levi.genericIso.symm (T.redM.isConnectedReductive_algebraMap F)
  have : Smooth M.X.hom := hM.smooth
  have : LocallyOfFiniteType M.X.hom := inferInstance
  have : Mono m.hom.hom := L'.centralizer.1
  -- a maximal split torus `S` of `M` through the image of `A_R`
  obtain ⟨E⟩ := IsSplitTorus.nonempty_fppfImage L₀.split (L₀.fM ≫ L.rM)
  obtain ⟨S, iS, hS, f, hf⟩ := exists_maximalSplitTorus_extension M E.inclusion E.isSplitSubtorus
  let p : L₀.torus ⟶ S := Additive.ofMul (CommGroupScheme.groupHom E.projection ≫ f)
  have hp : CommGroupScheme.groupHom p ≫ iS = L₀.fM ≫ L.rM := by
    change (CommGroupScheme.groupHom E.projection ≫ f) ≫ iS = _
    rw [Category.assoc, hf, E.factorization]
  have : Mono iS.hom.hom.left := hS.isSplitSubtorus.mono
  have hmono : Mono (iS ≫ m).hom.hom.left := by
    rw [Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  obtain ⟨β, hβs, -, hβQ⟩ := hform S (iS ≫ m) hS.isSplitSubtorus.1 hmono
  have hval : ∀ x : cocharacterLattice L₀.torus,
      Q (CommGroupScheme.groupHom x ≫ L₀.fM ≫ L.rM ≫ m) =
        β ((1 : ℝ) ⊗ₜ[ℤ] (x ≫ p)) ((1 : ℝ) ⊗ₜ[ℤ] (x ≫ p)) := by
    intro x
    rw [hβQ]
    change _ = Q ((CommGroupScheme.groupHom x ≫ CommGroupScheme.groupHom p) ≫ iS ≫ m)
    rw [Category.assoc, ← Category.assoc (CommGroupScheme.groupHom p), hp, Category.assoc]
  -- `A_M̃` is central in `M` and fixed by `δM`
  have hfM : ∀ n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ M.X,
      L'.fM ≫ (M.innerIso n).hom = L'.fM := by
    intro n
    apply cancel_of_mono m
    have hmem : n ≫ m.hom.hom ∈
        (torusCentralizer (CommGroupScheme.groupHom L'.f ≫ i')).carrier (Over.mk (𝟙 _)) := by
      rw [← L'.centralizer.2]
      exact SubgroupFunctor.mem_range.2 ⟨n, rfl⟩
    rw [Category.assoc, innerIso_hom_comp, ← Category.assoc, L'.inLevi]
    exact (mem_torusCentralizer_base_iff _ _).1 hmem
  have hfδ : L'.fM ≫ T.δM.hom = L'.fM := by
    apply cancel_of_mono m
    rw [Category.assoc, ← T.preserves, ← Category.assoc, L'.inLevi, Category.assoc]
    exact L'.fixed
  have hmu : CommGroupScheme.groupHom ((ν' ≫ g) ≫ p) ≫ iS =
      CommGroupScheme.groupHom ν' ≫ L'.fM := by
    change ((CommGroupScheme.groupHom ν' ≫ CommGroupScheme.groupHom g) ≫
      CommGroupScheme.groupHom p) ≫ iS = _
    simp only [Category.assoc]
    rw [hp, hg]
  have hmuc : ∀ n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ M.X,
      CommGroupScheme.groupHom ((ν' ≫ g) ≫ p) ≫ iS ≫ (M.innerIso n).hom =
        CommGroupScheme.groupHom ((ν' ≫ g) ≫ p) ≫ iS := by
    intro n
    rw [← Category.assoc, hmu, Category.assoc, hfM]
  have hmuδ : CommGroupScheme.groupHom ((ν' ≫ g) ≫ p) ≫ iS ≫ T.δM.hom =
      CommGroupScheme.groupHom ((ν' ≫ g) ≫ p) ≫ iS := by
    rw [← Category.assoc, hmu, Category.assoc, hfδ]
  -- the `θ`-fixed characters kill `ν` in `S`
  have hνS : ∀ χ : rationalCharacters M, characterRestrict T.δM.hom χ = χ →
      pair S ((1 : ℝ) ⊗ₜ[ℤ] characterRestrict iS χ) ((1 : ℝ) ⊗ₜ[ℤ] (ν ≫ p)) = 0 := by
    intro χ hχ
    have hfix : ∀ x, rationalCharacterEval χ (T.leviAction x) = rationalCharacterEval χ x := by
      intro x
      change rationalCharacterEval χ (rationalPoints.map T.δM.hom x) = _
      rw [← rationalCharacterEval_characterRestrict, hχ]
    have h0 := hν ⟨χ, hfix⟩
    rw [pair_tmul_tmul, one_mul, one_mul]
    have heq : latticePairing S (characterRestrict iS χ) (ν ≫ p) =
        latticePairing L₀.torus (restrictCharacter (L₀.fM ≫ L.rM) χ) ν := by
      rw [latticePairing_apply, latticePairing_apply]
      congr 1
      change Additive.ofMul ((CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom p) ≫
          iS ≫ Additive.toMul χ) =
        Additive.ofMul (CommGroupScheme.groupHom ν ≫ (L₀.fM ≫ L.rM) ≫ Additive.toMul χ)
      rw [← hp]
      simp only [Category.assoc]
    rw [heq, h0, Int.cast_zero]
  have hcore := orthogonal_of_fixedCharacters hM m T.δ.hom T.δM T.preserves Q hconj hδ iS hS hβs
    hβQ ((ν' ≫ g) ≫ p) hmuc hmuδ ((1 : ℝ) ⊗ₜ[ℤ] (ν ≫ p)) hνS
  rw [hval, hval, hval, Preadditive.add_comp]
  simp only [tmul_add, map_add, LinearMap.add_apply]
  rw [hβs.eq ((1 : ℝ) ⊗ₜ[ℤ] ((ν' ≫ g) ≫ p)) ((1 : ℝ) ⊗ₜ[ℤ] (ν ≫ p)), hcore]
  ring

end Langlands.Endoscopy.Weighted
