import Langlands.Covering.KazhdanPatterson.LocallyCharacterDecomposition

/-! # Coinduction across a commuting abelian subgroup as a sum of extensions

Kaplan–Lapid–Zou, Lemma 3.4 (3), formula (3.5): let `Z` and `H` be subgroups of a group with
`Z` commutative, `Z` centralizing `H` and `Z ∩ H` of finite index in `Z`. For a character `θ` of
`Z` and a representation `τ` of `H` that is locally-`θ` on `Z ∩ H`, the coinduction of `τ` from
`H` to `Z ⊔ H` is isomorphic to the direct sum of the extensions `τ[θ']` of Lemma 3.4 (1), `θ'`
running over the characters of `Z` that agree with `θ` on `Z ∩ H`. The extensions are built with
an exponent `d ≠ 0` such that `z ^ d ∈ H` for every `z ∈ Z`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup

universe uG uV uW

section Coinduction

variable {G : Type uG} [Group G] (Z H : Subgroup G)
  (hZH : Z ≤ centralizer (H : Set G)) (hZZ : Z ≤ centralizer (Z : Set G))
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

include hZH hZZ in
/-- If `Z` is commutative and centralizes `H`, an element of `Z` commutes with every element of
`Z ⊔ H`. -/
theorem inclusion_left_mul_comm (z : Z) (g : ↥(Z ⊔ H)) :
    Subgroup.inclusion le_sup_left z * g = g * Subgroup.inclusion le_sup_left z := by
  obtain ⟨⟨z', h'⟩, rfl⟩ := commutingProductHom_surjective Z H hZH g
  apply Subtype.ext
  change (z : G) * ((z' : G) * h') = (z' : G) * h' * z
  rw [← mul_assoc, ← hZZ z.2 z' z'.2, mul_assoc, ← hZH z.2 h' h'.2, ← mul_assoc]

include hZH hZZ in
/-- On the coinduction of `τ` from `H` to `Z ⊔ H`, an element `z` of `Z ∩ H` acts pointwise by
`τ z`, and so do the powers of `π z - c`. -/
theorem coind_inclusion_sub_pow_apply (τ : Representation ℂ H V) (z : Z) (hz : (z : G) ∈ H)
    (c : ℂ) (m : ℕ)
    (f : Representation.coindV (Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H)) τ)
    (x : ↥(Z ⊔ H)) :
    (((τ.coind (Subgroup.inclusion le_sup_right) (Subgroup.inclusion le_sup_left z) -
        algebraMap ℂ (Module.End ℂ
          (Representation.coindV (Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H)) τ)) c) ^ m) f).1 x =
      ((τ ⟨z, hz⟩ - algebraMap ℂ (Module.End ℂ V) c) ^ m) (f.1 x) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
    congr 1
    rw [LinearMap.sub_apply, LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, Submodule.coe_smul,
      Pi.smul_apply]
    congr 1
    change f.1 (x * Subgroup.inclusion le_sup_left z) = _
    rw [← inclusion_left_mul_comm Z H hZH hZZ z x]
    have e : Subgroup.inclusion (le_sup_left : Z ≤ Z ⊔ H) z =
        Subgroup.inclusion le_sup_right ⟨(z : G), hz⟩ := Subtype.ext rfl
    rw [e]
    exact f.2 ⟨z, hz⟩ x

include hZH hZZ in
/-- If `Z ∩ H` has finite index in `Z` and `τ` is locally-`θ` on `Z ∩ H`, so is the
coinduction of `τ` from `H` to `Z ⊔ H`, with an exponent common to all elements of `Z ∩ H`. -/
theorem locallyCharacterCompatible_coind_inclusion [(H.subgroupOf Z).FiniteIndex]
    (θ : Z →* ℂˣ) (τ : Representation ℂ H V) (hτ : LocallyCharacterCompatible Z H θ τ)
    (f : Representation.coindV (Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H)) τ) :
    ∃ m : ℕ, ∀ z : Z, (z : G) ∈ H →
      ((τ.coind (Subgroup.inclusion le_sup_right) (Subgroup.inclusion le_sup_left z) -
        algebraMap ℂ (Module.End ℂ
          (Representation.coindV (Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H)) τ)) (θ z)) ^ m) f = 0 := by
  classical
  have : Finite (Z ⧸ H.subgroupOf Z) := Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (Z ⧸ H.subgroupOf Z)
  choose M hM using fun q : Z ⧸ H.subgroupOf Z =>
    hτ (f.1 (Subgroup.inclusion le_sup_left q.out))
  refine ⟨Finset.univ.sup M, fun z hz => Subtype.ext (funext fun x => ?_)⟩
  rw [coind_inclusion_sub_pow_apply Z H hZH hZZ τ z hz]
  change _ = (0 : V)
  obtain ⟨⟨z', h'⟩, rfl⟩ := commutingProductHom_surjective Z H hZH x
  set q : Z ⧸ H.subgroupOf Z := (z' : Z ⧸ H.subgroupOf Z) with hq_def
  obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul (H.subgroupOf Z) z'
  have hyH : ((y : Z) : G) ∈ H := y.2
  set k : H := ⟨((y : Z) : G)⁻¹, H.inv_mem hyH⟩ * h' with hk_def
  have hx : commutingProductHom Z H hZH (z', h') =
      Subgroup.inclusion le_sup_right k * Subgroup.inclusion le_sup_left q.out := by
    apply Subtype.ext
    have hz' : (z' : G) = (q.out : G) * ((y : Z) : G)⁻¹ := by
      rw [hq_def, hy]
      simp
    change (z' : G) * h' = (((y : Z) : G)⁻¹ * h') * q.out
    rw [hz', mul_assoc]
    exact (hZH q.out.2 _ (H.mul_mem (H.inv_mem hyH) h'.2)).symm
  rw [hx, f.2 k]
  have hc : Commute ((τ ⟨z, hz⟩ - algebraMap ℂ (Module.End ℂ V) (θ z)) ^ (Finset.univ.sup M))
      (τ k) := by
    refine Commute.pow_left (Commute.sub_left ?_ (Algebra.commute_algebraMap_left _ _)) _
    exact (Commute.map (Subtype.ext (hZH z.2 k k.2).symm : Commute (⟨z, hz⟩ : H) k) τ)
  rw [← Module.End.mul_apply, hc.eq, Module.End.mul_apply,
    Module.End.pow_map_zero_of_le (Finset.le_sup (Finset.mem_univ q)) (hM q z hz), map_zero]

variable {d : ℕ} (hd : d ≠ 0) (hdH : ∀ z : Z, (z : G) ^ d ∈ H)

/-- For a character `θ'` of `Z` with `τ` locally-`θ'` on `Z ∩ H`, the intertwining map
`v ↦ (g ↦ τ[θ'](g) v)` from the extension `τ[θ']` of Kaplan–Lapid–Zou Lemma 3.4 (1) to the
coinduction of `τ` from `H` to `Z ⊔ H`. -/
def extensionCoindMap (τ : Representation ℂ H V) (θ' : Z →* ℂˣ)
    (hτ' : LocallyCharacterCompatible Z H θ' τ) :
    (locallyCharacterExtension Z H hZH hZZ hd hdH θ' τ hτ').IntertwiningMap
      (τ.coind (Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H))) where
  toFun v := ⟨fun g => locallyCharacterExtension Z H hZH hZZ hd hdH θ' τ hτ' g v,
    fun h g => by
      change locallyCharacterExtension Z H hZH hZZ hd hdH θ' τ hτ'
          (Subgroup.inclusion le_sup_right h * g) v =
        τ h (locallyCharacterExtension Z H hZH hZZ hd hdH θ' τ hτ' g v)
      rw [map_mul, Module.End.mul_apply, locallyCharacterExtension_inclusion_right]⟩
  map_add' v w := Subtype.ext (funext fun g => map_add _ v w)
  map_smul' c v := Subtype.ext (funext fun g => map_smul _ c v)
  isIntertwining' x := LinearMap.ext fun v => Subtype.ext (funext fun g => by
    change locallyCharacterExtension Z H hZH hZZ hd hdH θ' τ hτ' g
        (locallyCharacterExtension Z H hZH hZZ hd hdH θ' τ hτ' x v) =
      locallyCharacterExtension Z H hZH hZZ hd hdH θ' τ hτ' (g * x) v
    rw [map_mul, Module.End.mul_apply])

theorem extensionCoindMap_apply (τ : Representation ℂ H V) (θ' : Z →* ℂˣ)
    (hτ' : LocallyCharacterCompatible Z H θ' τ) (v : V) (g : ↥(Z ⊔ H)) :
    (extensionCoindMap Z H hZH hZZ hd hdH τ θ' hτ' v).1 g =
      locallyCharacterExtension Z H hZH hZZ hd hdH θ' τ hτ' g v :=
  rfl

/-- Evaluation at `1` is a left inverse of `extensionCoindMap`. -/
theorem extensionCoindMap_apply_one (τ : Representation ℂ H V) (θ' : Z →* ℂˣ)
    (hτ' : LocallyCharacterCompatible Z H θ' τ) (v : V) :
    (extensionCoindMap Z H hZH hZZ hd hdH τ θ' hτ' v).1 1 = v := by
  rw [extensionCoindMap_apply, map_one, Module.End.one_apply]

/-- The image of `extensionCoindMap` lies in the `θ'`-part along `Z`. -/
theorem extensionCoindMap_mem_characterPart (τ : Representation ℂ H V) (θ' : Z →* ℂˣ)
    (hτ' : LocallyCharacterCompatible Z H θ' τ) (v : V) :
    extensionCoindMap Z H hZH hZZ hd hdH τ θ' hτ' v ∈
      characterPart (τ.coind (Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H)))
        (Subgroup.inclusion le_sup_left) θ' :=
  map_mem_characterPart _ _ _ (extensionCoindMap Z H hZH hZZ hd hdH τ θ' hτ')
    ((mem_characterPart _ _ θ' (v := v)).mpr
      (isLocallyCharacter_locallyCharacterExtension Z H hZH hZZ hd hdH θ' τ hτ' v))

omit [AddCommGroup V] [Module ℂ V] in
include hZH hZZ in
/-- For a representation of `Z ⊔ H` with `Z` commutative and centralizing `H`, the `θ'`-part
along `Z` is a subrepresentation. -/
def supCharacterPart {W : Type*} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ ↥(Z ⊔ H) W) (θ' : Z →* ℂˣ) : Subrepresentation π where
  toSubmodule := characterPart π (Subgroup.inclusion le_sup_left) θ'
  apply_mem_toSubmodule g v := by
    intro hv
    obtain ⟨m, hm⟩ := (mem_characterPart π _ θ').mp hv
    refine (mem_characterPart π _ θ').mpr ⟨m, fun y => ?_⟩
    have hc : Commute (π g)
        (π (Subgroup.inclusion le_sup_left y) - algebraMap ℂ (Module.End ℂ W) (θ' y)) :=
      (Commute.map (inclusion_left_mul_comm Z H hZH hZZ y g).symm π).sub_right
        (Algebra.commutes _ _).symm
    rw [← Module.End.mul_apply, ← (hc.pow_right m).eq, Module.End.mul_apply, hm y, map_zero]

/-- An intertwining map `e` from the restriction to `H` of a representation `π` of `Z ⊔ H` that
is locally-`θ'` on `Z` to a representation `τ` of `H` intertwines `π` with the extension
`τ[θ']`: `e (π g w) = τ[θ'](g) (e w)`. -/
theorem map_apply_eq_locallyCharacterExtension {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ ↥(Z ⊔ H) W) (θ' : Z →* ℂˣ)
    (hπ : IsLocallyCharacter π (Subgroup.inclusion le_sup_left) θ') (τ : Representation ℂ H V)
    (hτ' : LocallyCharacterCompatible Z H θ' τ)
    (e : Representation.IntertwiningMap
      (π.comp (Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H))) τ)
    (g : ↥(Z ⊔ H)) (w : W) :
    e (π g w) = locallyCharacterExtension Z H hZH hZZ hd hdH θ' τ hτ' g (e w) := by
  have hρ := eq_locallyCharacterExtension_restriction Z H hZH hZZ hd hdH θ' π hπ
  have key := LinearMap.congr_fun ((locallyCharacterExtensionMap Z H hZH hZZ hd hdH θ'
    (π.comp (Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H)))
    (locallyCharacterCompatible_of_isLocallyCharacter π hπ) τ hτ' e).isIntertwining' g) w
  exact (congrArg (fun σ : Representation ℂ ↥(Z ⊔ H) W => e (σ g w)) hρ).trans key

/-- Every function `f` in the `θ'`-part along `Z` of the coinduction of `τ` from `H` to
`Z ⊔ H` is the image of its value at `1` under `extensionCoindMap`, that is,
`f(g) = τ[θ'](g) f(1)`. -/
theorem extensionCoindMap_apply_one_eq (τ : Representation ℂ H V) (θ' : Z →* ℂˣ)
    (hτ' : LocallyCharacterCompatible Z H θ' τ)
    {f : Representation.coindV (Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H)) τ}
    (hf : f ∈ characterPart (τ.coind (Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H)))
      (Subgroup.inclusion le_sup_left) θ') :
    extensionCoindMap Z H hZH hZZ hd hdH τ θ' hτ' (f.1 1) = f := by
  let P := supCharacterPart Z H hZH hZZ
    (τ.coind (Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H))) θ'
  have hloc : IsLocallyCharacter P.toRepresentation (Subgroup.inclusion le_sup_left) θ' :=
    fun (w : P.toSubmodule) => by
      obtain ⟨m, hm⟩ := (mem_characterPart _ _ θ').mp w.property
      exact ⟨m, fun y => Subtype.ext (by rw [coe_subrep_sub_pow_apply]; exact hm y)⟩
  let ev : Representation.IntertwiningMap
      (P.toRepresentation.comp (Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H))) τ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      { toFun := fun (w : P.toSubmodule) => w.1.1 1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (fun h (w : P.toSubmodule) => by
        change w.1.1 ((1 : ↥(Z ⊔ H)) * Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H) h) =
          τ h (w.1.1 1)
        rw [one_mul, ← mul_one (Subgroup.inclusion le_sup_right h)]
        exact w.1.2 h 1)
  refine Subtype.ext (funext fun g => ?_)
  have h1 : f.1 (1 * g) = locallyCharacterExtension Z H hZH hZZ hd hdH θ' τ hτ' g (f.1 1) :=
    map_apply_eq_locallyCharacterExtension Z H hZH hZZ hd hdH P.toRepresentation θ' hloc τ hτ'
      ev g (⟨f, hf⟩ : P.toSubmodule)
  rw [one_mul] at h1
  exact h1.symm

include hZH hZZ in
/-- The parts along `Z` of the coinduction of `τ`, for the characters of `Z` agreeing with `θ`
on `Z ∩ H`, span it: Kaplan–Lapid–Zou (2.3b) through the Library's
`iSup_characterPart_eq_top`, applied inside the group `Z ⊔ H`. -/
theorem iSup_characterPart_coind_eq_top [(H.subgroupOf Z).FiniteIndex] (θ : Z →* ℂˣ)
    (τ : Representation ℂ H V) (hτ : LocallyCharacterCompatible Z H θ τ) :
    ⨆ θ' : {θ' : Z →* ℂˣ // ∀ z : Z, (z : G) ∈ H → θ' z = θ z},
      characterPart (τ.coind (Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H)))
        (Subgroup.inclusion le_sup_left) θ'.1 = ⊤ := by
  set π := τ.coind (Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H)) with hπ_def
  let L' : Subgroup ↥(Z ⊔ H) := Z.subgroupOf (Z ⊔ H)
  let B' : Subgroup ↥(Z ⊔ H) := H.subgroupOf (Z ⊔ H)
  let eZ : L' ≃* Z := Subgroup.subgroupOfEquivOfLe le_sup_left
  have hLL : L' ≤ centralizer (L' : Set ↥(Z ⊔ H)) := fun a ha b hb =>
    Subtype.ext (hZZ ha (b : G) hb)
  have hLB : L' ≤ centralizer (B' : Set ↥(Z ⊔ H)) := fun a ha b hb =>
    Subtype.ext (hZH ha (b : G) hb)
  have : (B'.subgroupOf L').FiniteIndex := ⟨by
    change B'.relIndex L' ≠ 0
    rw [Subgroup.relIndex_subgroupOf le_sup_left]
    exact Subgroup.FiniteIndex.index_ne_zero⟩
  let θ'' : L' →* ℂˣ := θ.comp eZ.toMonoidHom
  have hπ' : LocallyCharacterCompatible L' B' θ'' (π.comp B'.subtype) := fun f => by
    obtain ⟨m, hm⟩ := locallyCharacterCompatible_coind_inclusion Z H hZH hZZ θ τ hτ f
    exact ⟨m, fun z hz => hm (eZ z) hz⟩
  have htop := iSup_characterPart_eq_top π hLL hLB θ'' hπ'
  rw [eq_top_iff, ← htop]
  refine iSup_le fun θ''' => ?_
  let θ' : Z →* ℂˣ := θ'''.1.comp eZ.symm.toMonoidHom
  have hθ' : ∀ z : Z, (z : G) ∈ H → θ' z = θ z := fun z hz => by
    have h := θ'''.2 (eZ.symm z) hz
    change θ'''.1 (eZ.symm z) = θ (eZ (eZ.symm z)) at h
    rw [MulEquiv.apply_symm_apply] at h
    exact h
  refine le_trans ?_ (le_iSup _ (⟨θ', hθ'⟩ :
    {θ' : Z →* ℂˣ // ∀ z : Z, (z : G) ∈ H → θ' z = θ z}))
  intro v hv
  obtain ⟨m, hm⟩ := (mem_characterPart π L'.subtype θ'''.1).mp hv
  exact (mem_characterPart π _ θ').mpr ⟨m, fun z => hm (eZ.symm z)⟩

open scoped Classical in
/-- The sum over the characters `θ'` of `Z` agreeing with `θ` on `Z ∩ H` of the maps
`extensionCoindMap`: an intertwining map from `⨁_{θ'} τ[θ']` to the coinduction of `τ` from `H`
to `Z ⊔ H`, through the `θ'`-parts along `Z`. -/
def sumExtensionCoindMap (θ : Z →* ℂˣ) (τ : Representation ℂ H V)
    (hτ : LocallyCharacterCompatible Z H θ τ) :
    (Representation.directSum fun θ' : {θ' : Z →* ℂˣ // ∀ z : Z, (z : G) ∈ H → θ' z = θ z} =>
        locallyCharacterExtension Z H hZH hZZ hd hdH θ'.1 τ (hτ.congr θ'.2)).IntertwiningMap
      (τ.coind (Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H))) where
  toLinearMap :=
    DirectSum.coeLinearMap (fun θ' : {θ' : Z →* ℂˣ // ∀ z : Z, (z : G) ∈ H → θ' z = θ z} =>
        characterPart (τ.coind (Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H)))
          (Subgroup.inclusion le_sup_left) θ'.1) ∘ₗ
      DirectSum.lmap fun θ' =>
        (extensionCoindMap Z H hZH hZZ hd hdH τ θ'.1 (hτ.congr θ'.2)).toLinearMap.codRestrict _
          (extensionCoindMap_mem_characterPart Z H hZH hZZ hd hdH τ θ'.1 (hτ.congr θ'.2))
  isIntertwining' x := by
    refine DirectSum.linearMap_ext ℂ fun θ' => LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, Representation.directSum_apply, DirectSum.lmap_lof,
      DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply]
    exact LinearMap.congr_fun
      ((extensionCoindMap Z H hZH hZZ hd hdH τ θ'.1 (hτ.congr θ'.2)).isIntertwining' x) v

open scoped Classical in
/-- `sumExtensionCoindMap` is bijective: the `θ'`-parts along `Z` of the coinduction are
independent and span it, and `extensionCoindMap` maps `τ[θ']` onto the `θ'`-part. -/
theorem sumExtensionCoindMap_bijective [(H.subgroupOf Z).FiniteIndex] (θ : Z →* ℂˣ)
    (τ : Representation ℂ H V) (hτ : LocallyCharacterCompatible Z H θ τ) :
    Function.Bijective (sumExtensionCoindMap Z H hZH hZZ hd hdH θ τ hτ) := by
  set π := τ.coind (Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H)) with hπ_def
  have hY : ∀ y y' : Z, Commute (Subgroup.inclusion (le_sup_left : Z ≤ Z ⊔ H) y)
      (Subgroup.inclusion le_sup_left y') := fun y y' => Subtype.ext (hZZ y'.2 y y.2)
  have hind : iSupIndep fun θ' : {θ' : Z →* ℂˣ // ∀ z : Z, (z : G) ∈ H → θ' z = θ z} =>
      characterPart π (Subgroup.inclusion le_sup_left) θ'.1 :=
    (iSupIndep_characterPart π (Subgroup.inclusion le_sup_left) hY).comp Subtype.val_injective
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind
    (iSup_characterPart_coind_eq_top Z H hZH hZZ θ τ hτ)
  have hE : Function.Bijective (DirectSum.lmap fun θ' :
      {θ' : Z →* ℂˣ // ∀ z : Z, (z : G) ∈ H → θ' z = θ z} =>
        (extensionCoindMap Z H hZH hZZ hd hdH τ θ'.1 (hτ.congr θ'.2)).toLinearMap.codRestrict _
          (extensionCoindMap_mem_characterPart Z H hZH hZZ hd hdH τ θ'.1 (hτ.congr θ'.2))) := by
    refine ⟨(DirectSum.lmap_injective _).mpr fun θ' v w h => ?_,
      (DirectSum.lmap_surjective _).mpr fun θ' x => ?_⟩
    · have h1 := congrArg (fun x : characterPart π (Subgroup.inclusion le_sup_left) θ'.1 =>
        x.1.1 1) h
      exact (extensionCoindMap_apply_one Z H hZH hZZ hd hdH τ θ'.1 (hτ.congr θ'.2) v).symm.trans
        (h1.trans (extensionCoindMap_apply_one Z H hZH hZZ hd hdH τ θ'.1 (hτ.congr θ'.2) w))
    · exact ⟨x.1.1 1, Subtype.ext
        (extensionCoindMap_apply_one_eq Z H hZH hZZ hd hdH τ θ'.1 (hτ.congr θ'.2) x.2)⟩
  exact hint.comp hE

open scoped Classical in
/-- Kaplan–Lapid–Zou Lemma 3.4 (3), formula (3.5): let `Z` be commutative (`hZZ`), centralize
`H` (`hZH`) and contain `Z ∩ H` with finite index, let `d ≠ 0` with `z ^ d ∈ H` for all `z ∈ Z`,
and let `τ` be locally-`θ` on `Z ∩ H` (`hτ`). Then the coinduction of `τ` from `H` to `Z ⊔ H`
is isomorphic to the direct sum of the extensions `τ[θ']`, `θ'` running over the characters of
`Z` that agree with `θ` on `Z ∩ H`. -/
def coindExtensionsEquiv [(H.subgroupOf Z).FiniteIndex] (θ : Z →* ℂˣ)
    (τ : Representation ℂ H V) (hτ : LocallyCharacterCompatible Z H θ τ) :
    Representation.Equiv (τ.coind (Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H)))
      (Representation.directSum fun θ' : {θ' : Z →* ℂˣ // ∀ z : Z, (z : G) ∈ H → θ' z = θ z} =>
        locallyCharacterExtension Z H hZH hZZ hd hdH θ'.1 τ (hτ.congr θ'.2)) :=
  ((sumExtensionCoindMap Z H hZH hZZ hd hdH θ τ hτ).ofBijective
    (sumExtensionCoindMap_bijective Z H hZH hZZ hd hdH θ τ hτ)).symm

open scoped Classical in
/-- The inverse of `coindExtensionsEquiv` sends `v` in the summand `τ[θ']` to the function
`g ↦ τ[θ'](g) v`. -/
theorem coindExtensionsEquiv_symm_lof [(H.subgroupOf Z).FiniteIndex] (θ : Z →* ℂˣ)
    (τ : Representation ℂ H V) (hτ : LocallyCharacterCompatible Z H θ τ)
    (θ' : {θ' : Z →* ℂˣ // ∀ z : Z, (z : G) ∈ H → θ' z = θ z}) (v : V) :
    (coindExtensionsEquiv Z H hZH hZZ hd hdH θ τ hτ).symm
        (DirectSum.lof ℂ _ (fun _ => V) θ' v) =
      extensionCoindMap Z H hZH hZZ hd hdH τ θ'.1 (hτ.congr θ'.2) v := by
  change DirectSum.coeLinearMap _ (DirectSum.lmap _ (DirectSum.lof ℂ _ (fun _ => V) θ' v)) = _
  rw [DirectSum.lmap_lof, DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply]
  rfl

end Coinduction

end Langlands.KazhdanPatterson
