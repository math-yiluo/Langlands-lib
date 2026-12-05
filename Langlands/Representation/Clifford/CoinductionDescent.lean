import Langlands.Representation.Clifford.CoinductionIsotypic
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Covering.KazhdanPatterson.CentralCharacterExtension

/-!
# Descent of representations, central characters on coinductions, and a comparison of powers

A representation of `H` on which the kernel of a surjective homomorphism `φ : H → G` acts
trivially descends to `G`. Pulling back along a surjective homomorphism does not change the
subrepresentations, so semisimplicity and irreducibility transfer in both directions; finite
generation over the group algebra transfers from the pullback to the original representation.
A nonzero intertwiner between irreducible representations has a nonzero inverse intertwiner. A
subgroup `Z` of the centre of `L` contained in `K` acts by a character on the coinduction to `L`
of a representation of `K` on which `Z` acts by that character.

The last section combines these facts with the coinduction theorem
`exists_piRepresentation_equiv_of_coind`. For a normal subgroup `Q` of `H`, a homomorphism
`φ : Q → L` and a central subgroup `Z` of `L` with a character `ω`, the restriction to `Q` of a
representation `ρ` of `H` descends to the image of `φ` and extends by `ω` to `Z ⊔ φ(Q)`. Under a
conjugation compatibility of `φ` with a map `H → L`, the theorem
`exists_piRepresentation_equiv_comp_of_descent` compares powers of the pullback along `φ` of an
irreducible representation `τ` of `L` with powers of the restriction of `ρ` to `Q`.
-/

noncomputable section

namespace Langlands.Clifford

open Representation

universe uG uH uV uL uW

section Descent

variable {G : Type uG} [Group G] {H : Type uH} [Group H]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- The descent of a representation of `H` along a surjective homomorphism `φ : H → G` whose
kernel acts trivially. -/
def descendRepresentation (φ : H →* G) (hφ : Function.Surjective φ) (ρ : Representation ℂ H V)
    (hker : φ.ker ≤ ρ.asGroupHom.ker) : Representation ℂ G V :=
  (Units.coeHom _).comp (φ.liftOfSurjective hφ ⟨ρ.asGroupHom, hker⟩)

theorem descendRepresentation_apply (φ : H →* G) (hφ : Function.Surjective φ)
    (ρ : Representation ℂ H V) (hker : φ.ker ≤ ρ.asGroupHom.ker) (h : H) :
    descendRepresentation φ hφ ρ hker (φ h) = ρ h := by
  simp only [descendRepresentation, MonoidHom.comp_apply,
    MonoidHom.liftOfRightInverse_comp_apply, Units.coeHom_apply]
  rfl

theorem descendRepresentation_comp (φ : H →* G) (hφ : Function.Surjective φ)
    (ρ : Representation ℂ H V) (hker : φ.ker ≤ ρ.asGroupHom.ker) :
    (descendRepresentation φ hφ ρ hker).comp φ = ρ :=
  MonoidHom.ext fun h => descendRepresentation_apply φ hφ ρ hker h

/-- Pulling back along a surjective homomorphism does not change the subrepresentations. -/
def subrepresentationCompSurjectiveOrderIso (φ : H →* G) (hφ : Function.Surjective φ)
    (ρ : Representation ℂ G V) : Subrepresentation (ρ.comp φ) ≃o Subrepresentation ρ where
  toFun Y := ⟨Y.toSubmodule, fun g v hv => by
    obtain ⟨h, rfl⟩ := hφ g
    exact Y.apply_mem_toSubmodule h hv⟩
  invFun Y := ⟨Y.toSubmodule, fun h _ hv => Y.apply_mem_toSubmodule (φ h) hv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem isSemisimpleRepresentation_comp_iff (φ : H →* G) (hφ : Function.Surjective φ)
    (ρ : Representation ℂ G V) :
    IsSemisimpleRepresentation (ρ.comp φ) ↔ IsSemisimpleRepresentation ρ :=
  OrderIso.complementedLattice_iff (subrepresentationCompSurjectiveOrderIso φ hφ ρ)

theorem isIrreducible_comp_iff_of_surjective (φ : H →* G) (hφ : Function.Surjective φ)
    (ρ : Representation ℂ G V) : Representation.IsIrreducible (ρ.comp φ) ↔ ρ.IsIrreducible :=
  OrderIso.isSimpleOrder_iff (subrepresentationCompSurjectiveOrderIso φ hφ ρ)

/-- A representation is finitely generated over the group algebra as soon as its pullback along
some homomorphism is finitely generated over the group algebra of the source. -/
theorem finite_asModule_of_comp (φ : H →* G) (ρ : Representation ℂ G V)
    (h : Module.Finite (MonoidAlgebra ℂ H) (Representation.asModule (ρ.comp φ))) :
    Module.Finite (MonoidAlgebra ℂ G) ρ.asModule := by
  obtain ⟨s, hs⟩ := h.1
  let s' : Finset ρ.asModule := s
  refine ⟨⟨s', ?_⟩⟩
  let N : Submodule (MonoidAlgebra ℂ G) ρ.asModule :=
    Submodule.span (MonoidAlgebra ℂ G) (s' : Set ρ.asModule)
  let Y : Subrepresentation ρ := Subrepresentation.ofSubmodule' N
  let Y' : Subrepresentation (ρ.comp φ) :=
    ⟨Y.toSubmodule, fun h _ hv => Y.apply_mem_toSubmodule (φ h) hv⟩
  have hle : Submodule.span (MonoidAlgebra ℂ H)
      (s : Set (Representation.asModule (ρ.comp φ))) ≤ Subrepresentation.asSubmodule Y' :=
    Submodule.span_le.mpr fun x hx => (Submodule.subset_span hx : x ∈ N)
  rw [hs] at hle
  rw [eq_top_iff]
  intro x _
  have hx : (show Representation.asModule (ρ.comp φ) from x) ∈
      Subrepresentation.asSubmodule Y' := hle Submodule.mem_top
  exact hx

end Descent

section Schur

variable {G : Type uG} [Group G] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- A nonzero intertwiner between irreducible representations is invertible, so there is also a
nonzero intertwiner in the opposite direction. -/
theorem exists_intertwiningMap_symm_ne_zero {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible)
    (f : ρ.IntertwiningMap σ) (hf : f ≠ 0) : ∃ g : σ.IntertwiningMap ρ, g ≠ 0 := by
  have hρ' := (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hρ
  have hσ' := (Representation.irreducible_iff_isSimpleModule_asModule σ).mp hσ
  have hF : Representation.IntertwiningMap.equivLinearMapAsModule ρ σ f ≠ 0 :=
    fun h => hf ((LinearEquiv.map_eq_zero_iff _).mp h)
  have hb : Function.Bijective f := by
    have h := LinearMap.bijective_of_ne_zero hF
    exact h
  let e := Representation.IntertwiningMap.ofBijective f hb
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (Representation.IntertwiningMap.ext (LinearMap.ext h))
  refine ⟨e.symm.toIntertwiningMap, fun h0 => ?_⟩
  have h1 : e.symm (f v) = v := e.symm_apply_apply v
  have h2 : e.symm.toIntertwiningMap (f v) = 0 := by rw [h0]; rfl
  have hv0 : v ≠ 0 := fun h => hv (by rw [h, map_zero])
  exact hv0 (h1.symm.trans h2)

end Schur

section CoindCentral

variable {L : Type uL} [Group L] (K : Subgroup L) {W : Type uW} [AddCommGroup W] [Module ℂ W]
  (U : Representation ℂ K W) (Z : Subgroup L) (hZ : Z ≤ Subgroup.center L) (hZK : Z ≤ K)
  (ω : Z →* ℂˣ)

include hZ in
/-- A central subgroup contained in `K` acting on `U` by a character acts by the same character
on the coinduction of `U`. -/
theorem coind_apply_of_central
    (hU : ∀ (z : Z) (w : W), U ⟨z, hZK z.property⟩ w = (ω z : ℂ) • w)
    (z : Z) (f : coindV K.subtype U) :
    U.coind K.subtype z f = (ω z : ℂ) • f := by
  apply Subtype.ext
  funext x
  change f.1 (x * z) = (ω z : ℂ) • f.1 x
  have hc : x * (z : L) = (z : L) * x := Subgroup.mem_center_iff.mp (hZ z.property) x
  rw [hc]
  have h := f.2 ⟨z, hZK z.property⟩ x
  rw [hU] at h
  exact h

end CoindCentral

section PowerComparison

open Langlands.KazhdanPatterson (CentralCharacterCompatible centralCharacterExtension
  commutingProductHom commutingProductHom_surjective centralCharacterExtension_product
  centralCharacterExtension_inclusion_right centralCharacterExtension_inclusion_left
  centralCharacterExtensionSubrepresentationIso)

variable {L : Type uL} [Group L] {H : Type uH} [Group H] (Z : Subgroup L) {Q : Subgroup H}
  (φ : Q →* L) {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)

/-- A central subgroup centralizes the image of `φ`. -/
theorem le_centralizer_range (hZ : Z ≤ Subgroup.center L) :
    Z ≤ Subgroup.centralizer (φ.range : Set L) :=
  fun _ hz h _ => Subgroup.mem_center_iff.mp (hZ hz) h

/-- The restriction of `ρ` to `Q`, descended to the image of `φ : Q → L` when the kernel of `φ`
acts trivially. -/
def rangeDescent (hker : φ.ker ≤ (Representation.asGroupHom (ρ.comp Q.subtype)).ker) :
    Representation ℂ φ.range V :=
  descendRepresentation φ.rangeRestrict φ.rangeRestrict_surjective (ρ.comp Q.subtype)
    (by rw [MonoidHom.ker_rangeRestrict]; exact hker)

/-- The descended representation at the image of `q`. -/
theorem rangeDescent_apply (hker : φ.ker ≤ (Representation.asGroupHom (ρ.comp Q.subtype)).ker)
    (q : Q) :
    rangeDescent φ ρ hker (φ.rangeRestrict q) = ρ q :=
  descendRepresentation_apply _ _ _ _ q

/-- Pulling the descended representation back to `Q` recovers the restriction of `ρ`. -/
theorem rangeDescent_comp (hker : φ.ker ≤ (Representation.asGroupHom (ρ.comp Q.subtype)).ker) :
    (rangeDescent φ ρ hker).comp φ.rangeRestrict = ρ.comp Q.subtype :=
  descendRepresentation_comp _ _ _ _

/-- The descended representation acts through `ω` on the intersection of `Z` with the image. -/
theorem rangeDescent_compatible (ω : Z →* ℂˣ)
    (hker : φ.ker ≤ (Representation.asGroupHom (ρ.comp Q.subtype)).ker)
    (hcompat : ∀ (q : Q) (hq : φ q ∈ Z) (v : V), ρ q v = (ω ⟨φ q, hq⟩ : ℂ) • v) :
    CentralCharacterCompatible Z φ.range ω (rangeDescent φ ρ hker) := by
  intro z hz v
  obtain ⟨q, hq⟩ := hz
  have hqZ : φ q ∈ Z := hq ▸ z.property
  have h1 : (⟨(z : L), ⟨q, hq⟩⟩ : φ.range) = φ.rangeRestrict q := Subtype.ext hq.symm
  have h2 : (⟨φ q, hqZ⟩ : Z) = z := Subtype.ext hq
  rw [h1, rangeDescent_apply, hcompat q hqZ, h2]

/-- The extension of the descended representation to `Z ⊔ φ.range` in which the central
subgroup `Z` acts through `ω`. -/
def rangeExtension (hZ : Z ≤ Subgroup.center L) (ω : Z →* ℂˣ)
    (hker : φ.ker ≤ (Representation.asGroupHom (ρ.comp Q.subtype)).ker)
    (hcompat : ∀ (q : Q) (hq : φ q ∈ Z) (v : V), ρ q v = (ω ⟨φ q, hq⟩ : ℂ) • v) :
    Representation ℂ ↥(Z ⊔ φ.range) V :=
  centralCharacterExtension Z φ.range (le_centralizer_range Z φ hZ) ω (rangeDescent φ ρ hker)
    (rangeDescent_compatible Z φ ρ ω hker hcompat)

/-- The extension at a product `z φ(q)`. -/
theorem rangeExtension_apply (hZ : Z ≤ Subgroup.center L) (ω : Z →* ℂˣ)
    (hker : φ.ker ≤ (Representation.asGroupHom (ρ.comp Q.subtype)).ker)
    (hcompat : ∀ (q : Q) (hq : φ q ∈ Z) (v : V), ρ q v = (ω ⟨φ q, hq⟩ : ℂ) • v)
    (z : Z) (q : Q) (v : V) :
    rangeExtension Z φ ρ hZ ω hker hcompat
        (commutingProductHom Z φ.range (le_centralizer_range Z φ hZ) (z, φ.rangeRestrict q)) v =
      (ω z : ℂ) • ρ q v := by
  rw [rangeExtension, centralCharacterExtension_product, rangeDescent_apply]

/-- The extension restricts to the descended representation on the image of `φ`. -/
theorem rangeExtension_comp_inclusion (hZ : Z ≤ Subgroup.center L) (ω : Z →* ℂˣ)
    (hker : φ.ker ≤ (Representation.asGroupHom (ρ.comp Q.subtype)).ker)
    (hcompat : ∀ (q : Q) (hq : φ q ∈ Z) (v : V), ρ q v = (ω ⟨φ q, hq⟩ : ℂ) • v) :
    (rangeExtension Z φ ρ hZ ω hker hcompat).comp (Subgroup.inclusion le_sup_right) =
      rangeDescent φ ρ hker :=
  MonoidHom.ext fun h => centralCharacterExtension_inclusion_right Z φ.range
    (le_centralizer_range Z φ hZ) ω (rangeDescent φ ρ hker)
    (rangeDescent_compatible Z φ ρ ω hker hcompat) h

/-- The extension at `φ(q)` is `ρ(q)`. -/
theorem rangeExtension_range (hZ : Z ≤ Subgroup.center L) (ω : Z →* ℂˣ)
    (hker : φ.ker ≤ (Representation.asGroupHom (ρ.comp Q.subtype)).ker)
    (hcompat : ∀ (q : Q) (hq : φ q ∈ Z) (v : V), ρ q v = (ω ⟨φ q, hq⟩ : ℂ) • v) (q : Q) :
    rangeExtension Z φ ρ hZ ω hker hcompat
        (Subgroup.inclusion le_sup_right (φ.rangeRestrict q)) = ρ q := by
  rw [rangeExtension, centralCharacterExtension_inclusion_right, rangeDescent_apply]

variable [Q.Normal]

/-- Conjugating a product `z' φ(q)` by `lift w * z` with `z, z'` central gives `z' φ(w q w⁻¹)`. -/
theorem conj_mul_range_eq (hZ : Z ≤ Subgroup.center L) (lift : H → L)
    (hlift : ∀ (w : H) (q : Q), lift w * φ q * (lift w)⁻¹ =
      φ ⟨w * q * w⁻¹, Subgroup.Normal.conj_mem ‹Q.Normal› _ q.property w⟩)
    (w : H) {z z' : L} (hz : z ∈ Z) (hz' : z' ∈ Z) (q : Q) :
    (lift w * z) * (z' * φ q) * (lift w * z)⁻¹ =
      z' * φ ⟨w * q * w⁻¹, Subgroup.Normal.conj_mem ‹Q.Normal› _ q.property w⟩ := by
  have h1 : z * (z' * φ q) = (z' * φ q) * z := (Subgroup.mem_center_iff.mp (hZ hz) _).symm
  have h2 : lift w * z' = z' * lift w := Subgroup.mem_center_iff.mp (hZ hz') _
  calc (lift w * z) * (z' * φ q) * (lift w * z)⁻¹
      = lift w * (z * (z' * φ q)) * z⁻¹ * (lift w)⁻¹ := by group
    _ = lift w * ((z' * φ q) * z) * z⁻¹ * (lift w)⁻¹ := by rw [h1]
    _ = (lift w * z') * φ q * (lift w)⁻¹ := by group
    _ = z' * (lift w * φ q * (lift w)⁻¹) := by rw [h2]; group
    _ = _ := by rw [hlift]

/-- If `L = lift(H) Z` and conjugation by `lift w` on the image of `φ` comes from conjugation by
`w` on `Q`, then `Z ⊔ φ(Q)` is normal in `L`. -/
theorem sup_range_normal (hZ : Z ≤ Subgroup.center L) (lift : H → L)
    (hlift : ∀ (w : H) (q : Q), lift w * φ q * (lift w)⁻¹ =
      φ ⟨w * q * w⁻¹, Subgroup.Normal.conj_mem ‹Q.Normal› _ q.property w⟩)
    (hgen : ∀ l : L, ∃ w : H, (lift w)⁻¹ * l ∈ Z) : (Z ⊔ φ.range).Normal := by
  refine ⟨fun k hk l => ?_⟩
  obtain ⟨w, hw⟩ := hgen l
  obtain ⟨⟨z', y⟩, he⟩ := commutingProductHom_surjective Z φ.range (le_centralizer_range Z φ hZ)
    ⟨k, hk⟩
  obtain ⟨q, hq⟩ := y.property
  have hk' : k = (z' : L) * φ q := by
    rw [hq]
    exact (congrArg Subtype.val he).symm
  have hl : l = lift w * ((lift w)⁻¹ * l) := (mul_inv_cancel_left _ _).symm
  rw [hk', hl, conj_mul_range_eq Z φ hZ lift hlift w hw z'.property q]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left z'.property)
    (Subgroup.mem_sup_right ⟨_, rfl⟩)

/-- The extension is isomorphic to each of its conjugates. -/
theorem nonempty_equiv_conjugate_rangeExtension (hZ : Z ≤ Subgroup.center L) (ω : Z →* ℂˣ)
    (lift : H → L)
    (hlift : ∀ (w : H) (q : Q), lift w * φ q * (lift w)⁻¹ =
      φ ⟨w * q * w⁻¹, Subgroup.Normal.conj_mem ‹Q.Normal› _ q.property w⟩)
    (hgen : ∀ l : L, ∃ w : H, (lift w)⁻¹ * l ∈ Z)
    (hker : φ.ker ≤ (Representation.asGroupHom (ρ.comp Q.subtype)).ker)
    (hcompat : ∀ (q : Q) (hq : φ q ∈ Z) (v : V), ρ q v = (ω ⟨φ q, hq⟩ : ℂ) • v) (x : L) :
    letI := sup_range_normal Z φ hZ lift hlift hgen
    Nonempty ((conjugateRepresentation (Z ⊔ φ.range) (rangeExtension Z φ ρ hZ ω hker hcompat)
      x).Equiv (rangeExtension Z φ ρ hZ ω hker hcompat)) := by
  have := sup_range_normal Z φ hZ lift hlift hgen
  obtain ⟨w, hw⟩ := hgen x
  let U := rangeExtension Z φ ρ hZ ω hker hcompat
  let e : V ≃ₗ[ℂ] V := LinearEquiv.ofLinearMap (ρ w⁻¹) (ρ w)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
  refine ⟨Representation.Equiv.mk e fun κ => ?_⟩
  apply LinearMap.ext
  intro v
  obtain ⟨⟨z', y⟩, rfl⟩ := commutingProductHom_surjective Z φ.range
    (le_centralizer_range Z φ hZ) κ
  obtain ⟨q, rfl⟩ := φ.rangeRestrict_surjective y
  let q' : Q := ⟨w * q * w⁻¹, Subgroup.Normal.conj_mem ‹Q.Normal› _ q.property w⟩
  have hc : MulAut.conjNormal x
      (commutingProductHom Z φ.range (le_centralizer_range Z φ hZ) (z', φ.rangeRestrict q)) =
      commutingProductHom Z φ.range (le_centralizer_range Z φ hZ) (z', φ.rangeRestrict q') := by
    apply Subtype.ext
    have hx : x = lift w * ((lift w)⁻¹ * x) := (mul_inv_cancel_left _ _).symm
    change x * ((z' : L) * φ q) * x⁻¹ = (z' : L) * φ q'
    rw [hx]
    exact conj_mul_range_eq Z φ hZ lift hlift w hw z'.property q
  change ρ w⁻¹ (U (MulAut.conjNormal x _) v) = U _ (ρ w⁻¹ v)
  rw [hc, rangeExtension_apply, rangeExtension_apply, map_smul]
  congr 1
  change (ρ w⁻¹ * ρ (w * q * w⁻¹)) v = (ρ q * ρ w⁻¹) v
  rw [← map_mul, ← map_mul]
  congr 2
  group

/-- The space of the coinduction of a complex representation is an additive group. Instance search
does not find this structure by itself. -/
local instance coindVAddCommGroup' {K : Subgroup L} {W : Type uV} [AddCommGroup W] [Module ℂ W]
    (U : Representation ℂ K W) : AddCommGroup (coindV K.subtype U) :=
  Submodule.addCommGroup _

/-- **Comparison through a descended extension.** Let `Q` be a normal subgroup of `H`, `φ : Q → L`
a homomorphism and `Z` a central subgroup of `L` with a character `ω`, and let `ρ` be a
representation of `H` whose restriction to `Q` is semisimple and finitely generated, on which
`ker φ` acts trivially and `Q ∩ φ⁻¹(Z)` acts through `ω ∘ φ`. Suppose a map `lift : H → L`
intertwines conjugation by `w` on `Q` with conjugation by `lift w` on the image of `φ`, and
`L = lift(H) Z`, and `Z ⊔ φ(Q)` has finite index in `L`. Let `τ` be an irreducible
representation of `L` that receives a nonzero map from every irreducible representation of `L`
on which `Z` acts through `ω` and whose pullback along `φ` receives a nonzero map from the
restriction of `ρ`. Then for some `k` the product of `k` copies of `τ ∘ φ` is isomorphic to the
product of `[L : Z ⊔ φ(Q)]` copies of the restriction of `ρ` to `Q`. -/
theorem exists_piRepresentation_equiv_comp_of_descent (hZ : Z ≤ Subgroup.center L)
    (ω : Z →* ℂˣ) (lift : H → L)
    (hlift : ∀ (w : H) (q : Q), lift w * φ q * (lift w)⁻¹ =
      φ ⟨w * q * w⁻¹, Subgroup.Normal.conj_mem ‹Q.Normal› _ q.property w⟩)
    (hgen : ∀ l : L, ∃ w : H, (lift w)⁻¹ * l ∈ Z) [(Z ⊔ φ.range).FiniteIndex]
    (hker : φ.ker ≤ (Representation.asGroupHom (ρ.comp Q.subtype)).ker)
    (hcompat : ∀ (q : Q) (hq : φ q ∈ Z) (v : V), ρ q v = (ω ⟨φ q, hq⟩ : ℂ) • v)
    (hss : IsSemisimpleRepresentation (ρ.comp Q.subtype))
    (hfg : Module.Finite (MonoidAlgebra ℂ Q) (Representation.asModule (ρ.comp Q.subtype)))
    {X : Type uW} [AddCommGroup X] [Module ℂ X] (τ : Representation ℂ L X)
    (hτ : τ.IsIrreducible)
    (hY : ∀ (Y : Type (max uL uV)) [AddCommGroup Y] [Module ℂ Y] (ρY : Representation ℂ L Y),
      ρY.IsIrreducible → (∀ (z : Z) (y : Y), ρY z y = (ω z : ℂ) • y) →
      ∀ T : IntertwiningMap (ρ.comp Q.subtype) (ρY.comp φ), T ≠ 0 →
        ∃ F : IntertwiningMap ρY τ, F ≠ 0) :
    ∃ k : ℕ, Nonempty (Representation.Equiv
      (piRepresentation fun _ : Fin k => τ.comp φ)
      (piRepresentation fun _ : Fin (Z ⊔ φ.range).index => ρ.comp Q.subtype)) := by
  have := sup_range_normal Z φ hZ lift hlift hgen
  let K := Z ⊔ φ.range
  let U := rangeExtension Z φ ρ hZ ω hker hcompat
  let D := rangeDescent φ ρ hker
  have hD : IsSemisimpleRepresentation D :=
    (isSemisimpleRepresentation_comp_iff φ.rangeRestrict φ.rangeRestrict_surjective D).mp
      (by rw [rangeDescent_comp]; exact hss)
  have hU : IsSemisimpleRepresentation U :=
    (OrderIso.complementedLattice_iff (centralCharacterExtensionSubrepresentationIso Z φ.range
      (le_centralizer_range Z φ hZ) ω D (rangeDescent_compatible Z φ ρ ω hker hcompat))).mpr hD
  have hDfin : Module.Finite (MonoidAlgebra ℂ φ.range) D.asModule :=
    finite_asModule_of_comp φ.rangeRestrict D (by rw [rangeDescent_comp]; exact hfg)
  have hUfin : Module.Finite (MonoidAlgebra ℂ K) U.asModule :=
    finite_asModule_of_comp (Subgroup.inclusion le_sup_right) U
      (by rw [rangeExtension_comp_inclusion]; exact hDfin)
  have hZK : Z ≤ K := le_sup_left
  have hY' : ∀ Y : Subrepresentation (U.coind K.subtype), IsAtom Y →
      (∃ T : IntertwiningMap U (Y.toRepresentation.comp K.subtype), T ≠ 0) →
        ∃ F : IntertwiningMap Y.toRepresentation τ, F ≠ 0 := by
    intro Y hYa ⟨T, hT⟩
    have hirr := FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom Y hYa
    have hω : ∀ (z : Z) (y : Y.toSubmodule), Y.toRepresentation z y = (ω z : ℂ) • y := by
      intro z y
      apply Subtype.ext
      exact coind_apply_of_central K U Z hZ hZK ω
        (fun z' v => centralCharacterExtension_inclusion_left _ _ _ _ _ _ z' v) z y.val
    let T' : IntertwiningMap (ρ.comp Q.subtype) (Y.toRepresentation.comp φ) :=
      { toLinearMap := T.toLinearMap
        isIntertwining' := fun q => by
          have h := T.isIntertwining' (Subgroup.inclusion le_sup_right (φ.rangeRestrict q))
          rw [rangeExtension_range] at h
          exact h }
    refine hY _ Y.toRepresentation hirr hω T' fun h0 => hT ?_
    apply IntertwiningMap.ext
    have h1 := congrArg IntertwiningMap.toLinearMap h0
    exact h1
  obtain ⟨k, ⟨E⟩⟩ := exists_piRepresentation_equiv_of_coind K U τ hU hUfin
    (nonempty_equiv_conjugate_rangeExtension Z φ ρ hZ ω lift hlift hgen hker hcompat) hτ hY'
  let ψ : Q →* K := (Subgroup.inclusion le_sup_right).comp φ.rangeRestrict
  have hUψ : U.comp ψ = ρ.comp Q.subtype :=
    MonoidHom.ext fun q => rangeExtension_range Z φ ρ hZ ω hker hcompat q
  refine ⟨k, ⟨Representation.Equiv.mk E.toLinearEquiv fun q => ?_⟩⟩
  have h := E.isIntertwining' (ψ q)
  have h2 : ∀ v : Fin K.index → V, (piRepresentation fun _ : Fin K.index => U) (ψ q) v =
      (piRepresentation fun _ : Fin K.index => ρ.comp Q.subtype) q v := by
    intro v
    funext i
    change U (ψ q) (v i) = ρ q (v i)
    rw [← MonoidHom.comp_apply U ψ, hUψ]
    rfl
  rw [show (piRepresentation fun _ : Fin K.index => U) (ψ q) =
      (piRepresentation fun _ : Fin K.index => ρ.comp Q.subtype) q from LinearMap.ext h2] at h
  exact h

end PowerComparison

end Langlands.Clifford
