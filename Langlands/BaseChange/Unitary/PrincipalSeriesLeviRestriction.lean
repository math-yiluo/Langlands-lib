import Langlands.BaseChange.Unitary.PrincipalSeriesInflation
import Langlands.BaseChange.Unitary.SimilitudeSeparationReduction

/-! # Restriction of unramified principal series along an embedding of Borel data

A `BorelEmbedding` of Borel data `BL` on `L` into Borel data `B` on `G` is a continuous
homomorphism `L → G` mapping the torus of `L` isomorphically onto the torus of `G`, and the
unipotent radical and the level of `L` into those of `G`. The main example is the inclusion of a
closed subgroup containing the torus, such as a standard Levi subgroup (`restrictEmbedding`).

Pulling functions back along the embedding maps the principal series `I_G(χ)` to the principal
series `I_L(e.character χ)`, where `e.character χ` is `χ` times the ratio of the two half moduli
(`restrictIntertwining`). If the unipotent radical of `G` is the product of the image of the
unipotent radical of `L` with elements whose conjugates by the image of `L` stay in the unipotent
radical (`UnipotentDecomposition`; for a standard Levi this is `U = U_M N_P`), the pullback
induces a torus-equivariant map of Jacquet modules (`jacquetRestrict`), surjective when
`I_L(e.character χ)` is irreducible.

This is the step of Labesse's proof of Proposition 8 (Labesse, *Fonctions élémentaires et lemme
fondamental pour le changement de base stable*, Duke Math. J. 61 (1990), pp. 525–526) that maps
the spherical subrepresentation of `I(χ)` onto the irreducible induction in the Levi subgroup of
`|χ|`. Counting Jacquet weights then gives `exists_sphericalLabels`: a spherical constituent that
is a subrepresentation of `I(χ)` has Weyl labels containing the stabilizer of `|χ|`. The last
section proves that irreducibility of principal series is invariant under twisting by a character
of `L` trivial on the unipotent radical and the level (`principalSeries_isIrreducible_of_unitary`).
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory

universe u

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

open Langlands.Group.RelativeWeyl

section Weyl

variable {L G : Type u} [Group L] [TopologicalSpace L] [Group G] [TopologicalSpace G]

/-- A continuous homomorphism `L → G` carrying the Borel data of `L` into those of `G`: it maps
the torus of `L` isomorphically onto the torus of `G`, and the unipotent radical and the level of
`L` into those of `G`. -/
structure BorelEmbedding (BL : BorelData L) (B : BorelData G) where
  /-- The underlying homomorphism. -/
  hom : L →* G
  continuous_hom : Continuous hom
  /-- The identification of the two tori. -/
  torusEquiv : BL.borel.M ≃* B.borel.M
  torusEquiv_apply (t : BL.borel.M) : ((torusEquiv t : B.borel.M) : G) = hom t
  map_unipotent (x : L) : x ∈ BL.borel.U → hom x ∈ B.borel.U
  map_level (x : L) : x ∈ BL.level.subgroup → hom x ∈ B.level.subgroup

namespace BorelEmbedding

variable {BL : BorelData L} {B : BorelData G} (e : BL.BorelEmbedding B)

theorem hom_torusEquiv_symm (t : B.borel.M) : e.hom (e.torusEquiv.symm t) = (t : G) := by
  rw [← e.torusEquiv_apply, MulEquiv.apply_symm_apply]

theorem exists_hom_eq (g : G) (hg : g ∈ B.borel.M) : ∃ m : BL.borel.M, e.hom m = g :=
  ⟨e.torusEquiv.symm ⟨g, hg⟩, e.hom_torusEquiv_symm ⟨g, hg⟩⟩

theorem hom_mem_torus (m : L) (hm : m ∈ BL.borel.M) : e.hom m ∈ B.borel.M := by
  have h := (e.torusEquiv ⟨m, hm⟩).2
  rwa [e.torusEquiv_apply] at h

/-- A normalizer element of the torus of `L` maps to a normalizer element of the torus of `G`. -/
def normalizerHom : normalizer BL.borel.M →* normalizer B.borel.M where
  toFun n := ⟨e.hom n, by
    rw [Subgroup.mem_normalizer_iff]
    intro g
    have hn := Subgroup.mem_normalizer_iff.mp n.2
    constructor
    · intro hg
      obtain ⟨m, hm⟩ := e.exists_hom_eq g hg
      have h1 : (n : L) * m * (n : L)⁻¹ ∈ BL.borel.M := (hn m).mp m.2
      have h2 := e.hom_mem_torus _ h1
      rwa [map_mul, map_mul, map_inv, hm] at h2
    · intro hg
      obtain ⟨m, hm⟩ := e.exists_hom_eq _ hg
      have h1 : (n : L)⁻¹ * m * (n : L) ∈ BL.borel.M := by
        apply (hn _).mpr
        have h3 : (n : L) * ((n : L)⁻¹ * m * (n : L)) * (n : L)⁻¹ = m := by group
        rw [h3]
        exact m.2
      have hg' : g = e.hom ((n : L)⁻¹ * m * (n : L)) := by
        rw [map_mul, map_mul, map_inv, hm]
        group
      rw [hg']
      exact e.hom_mem_torus _ h1⟩
  map_one' := Subtype.ext (map_one e.hom)
  map_mul' _ _ := Subtype.ext (map_mul e.hom _ _)

/-- The relative Weyl group of `L` maps to the relative Weyl group of `G`. -/
def weylMap : BL.W →* B.W :=
  QuotientGroup.map _ _ e.normalizerHom (by
    intro n hn
    rw [Subgroup.mem_comap]
    change e.hom (n : L) ∈ centralizer B.borel.M
    rw [Subgroup.mem_centralizer_iff]
    intro g hg
    obtain ⟨m, rfl⟩ := e.exists_hom_eq g hg
    have h := Subgroup.mem_centralizer_iff.mp hn (m : L) m.2
    rw [← map_mul, ← map_mul]
    exact congrArg e.hom h)

theorem weylMap_mk (n : normalizer BL.borel.M) :
    e.weylMap (QuotientGroup.mk n) = QuotientGroup.mk (e.normalizerHom n) := rfl

theorem weylMap_injective : Function.Injective e.weylMap := by
  rw [injective_iff_map_eq_one]
  intro w hw
  induction w using QuotientGroup.induction_on with
  | H n =>
    rw [weylMap, QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hw
    rw [QuotientGroup.eq_one_iff]
    change (n : L) ∈ centralizer BL.borel.M
    change e.hom (n : L) ∈ centralizer B.borel.M at hw
    rw [Subgroup.mem_centralizer_iff] at hw ⊢
    intro m hm
    have hc : (n : L) * m * (n : L)⁻¹ ∈ BL.borel.M :=
      (Subgroup.mem_normalizer_iff.mp n.2 m).mp hm
    have he : e.torusEquiv ⟨_, hc⟩ = e.torusEquiv ⟨m, hm⟩ := by
      apply Subtype.ext
      rw [e.torusEquiv_apply, e.torusEquiv_apply, map_mul, map_mul, map_inv,
        ← hw _ (e.hom_mem_torus m hm)]
      group
    have h := congrArg Subtype.val (e.torusEquiv.injective he)
    change (n : L) * m * (n : L)⁻¹ = m at h
    calc m * (n : L) = (n : L) * m * (n : L)⁻¹ * (n : L) := by rw [h]
      _ = (n : L) * m := by group

theorem torusEquiv_torusAction (w : BL.W) (t : BL.borel.M) :
    e.torusEquiv (torusAction _ w t) = torusAction B.borel.M (e.weylMap w) (e.torusEquiv t) := by
  induction w using QuotientGroup.induction_on with
  | H n =>
    apply Subtype.ext
    rw [e.weylMap_mk, torusAction_mk_apply, e.torusEquiv_apply, e.torusEquiv_apply]
    change e.hom ((n : L) * t * (n : L)⁻¹) = _
    rw [map_mul, map_mul, map_inv]
    rfl

end BorelEmbedding

/-- Restriction of Borel data to a closed subgroup containing the torus is an embedding. -/
def restrictEmbedding (B : BorelData G) (H : Subgroup G) (hH : IsClosed (H : Set G))
    (hM : B.borel.M ≤ H) : (B.restrict H hH hM).BorelEmbedding B where
  hom := H.subtype
  continuous_hom := continuous_subtype_val
  torusEquiv :=
    { toFun t := ⟨((t : H) : G), t.2⟩
      invFun t := ⟨⟨t, hM t.2⟩, t.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl }
  torusEquiv_apply _ := rfl
  map_unipotent _ h := h
  map_level _ h := h

end Weyl

section Character

variable {L G : Type u} [Group L] [TopologicalSpace L] [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace L] [NonarchimedeanGroup L]
  {BL : BorelData L} {B : BorelData G}

namespace BorelEmbedding

variable (e : BL.BorelEmbedding B)

/-- The ratio of the half modulus of `G` and the half modulus of `L` on the common torus. -/
def halfModulusRatio : BL.borel.M →* ℂˣ :=
  B.borel.halfModulus.comp e.torusEquiv.toMonoidHom * BL.borel.halfModulus⁻¹

/-- The inducing character of the restriction of a principal series of `G` to `L`. -/
def character (χ : B.UnramifiedCharacter) : BL.UnramifiedCharacter where
  toMonoidHom := χ.toMonoidHom.comp e.torusEquiv.toMonoidHom * e.halfModulusRatio
  trivial_on_level := by
    intro t ht
    have hL : ((t : L)) ∈ BL.level.subgroup := ht
    have hG : ((e.torusEquiv t : B.borel.M) : G) ∈ B.level.subgroup := by
      rw [e.torusEquiv_apply]
      exact e.map_level _ hL
    have h1 : χ.toMonoidHom (e.torusEquiv t) = 1 := χ.trivial_on_level hG
    have h2 : B.borel.halfModulus (e.torusEquiv t) = 1 :=
      ClosedSemidirect.halfModulus_eq_one_of_mem_compactOpen B.level.openSubgroup
        B.level.isCompact hG
    have h3 : BL.borel.halfModulus t = 1 :=
      ClosedSemidirect.halfModulus_eq_one_of_mem_compactOpen BL.level.openSubgroup
        BL.level.isCompact hL
    rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.comp_apply, halfModulusRatio,
      MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.inv_apply]
    simp only [MulEquiv.coe_toMonoidHom] at h1 h2 ⊢
    rw [h1, h2, h3]
    simp

end BorelEmbedding

namespace BorelEmbedding

variable (e : BL.BorelEmbedding B)

/-- The pullback to `L` of a vector of the principal series of `G`. -/
def restrictFunction (χ : B.UnramifiedCharacter) (f : B.principalSeries χ) :
    BL.principalSeries (e.character χ) :=
  BL.trivialRadical.normalizedFunctionOf _
    (fun x : L => (B.eval χ f (e.hom x) : ℂ))
    (by
      intro u m x
      have hc := B.trivialRadical.normalizedInductionFunctor_covariant _ f
        ⟨e.hom u, e.map_unipotent _ u.2⟩ (e.torusEquiv m) (e.hom x)
      have hx : e.hom ((u : L) * (m : L) * x) =
          e.hom u * ((e.torusEquiv m : B.borel.M) : G) * e.hom x := by
        rw [e.torusEquiv_apply, map_mul, map_mul]
      change B.eval χ f (e.hom ((u : L) * (m : L) * x)) = _
      rw [hx]
      refine hc.trans ?_
      change ((1 : ℂ) * (B.borel.halfModulus (e.torusEquiv m) : ℂ)) •
          ((χ.toMonoidHom (e.torusEquiv m) : ℂ) • B.eval χ f (e.hom x)) =
        ((1 : ℂ) * (BL.borel.halfModulus m : ℂ)) •
          (((χ.toMonoidHom (e.torusEquiv m) *
            (B.borel.halfModulus (e.torusEquiv m) * (BL.borel.halfModulus m)⁻¹) : ℂˣ) : ℂ) •
              B.eval χ f (e.hom x))
      have hne : (BL.borel.halfModulus m : ℂ) ≠ 0 := Units.ne_zero _
      simp only [one_mul, smul_eq_mul, Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp)
    ((B.trivialRadical.normalizedInductionFunctor_exists_openSubgroup _ f).choose.comap
      e.hom e.continuous_hom)
    (fun k x => by
      change B.eval χ f (e.hom (x * (k : L))) = B.eval χ f (e.hom x)
      rw [map_mul]
      exact (B.trivialRadical.normalizedInductionFunctor_exists_openSubgroup _ f).choose_spec
        ⟨e.hom k, k.2⟩ (e.hom x))

@[simp] theorem eval_restrictFunction (χ : B.UnramifiedCharacter) (f : B.principalSeries χ)
    (x : L) : BL.eval (e.character χ) (e.restrictFunction χ f) x = B.eval χ f (e.hom x) := rfl

/-- Pulling back functions from `G` to `L` intertwines the principal series. -/
def restrictIntertwining (χ : B.UnramifiedCharacter) :
    Representation.IntertwiningMap ((B.principalSeries χ).representation.comp e.hom)
      (BL.principalSeries (e.character χ)).representation where
  toFun f := e.restrictFunction χ f
  map_add' _ _ := BL.principalSeries_ext fun _ => rfl
  map_smul' _ _ := BL.principalSeries_ext fun _ => rfl
  isIntertwining' y := LinearMap.ext fun f => BL.principalSeries_ext fun x => by
    change B.eval χ f (e.hom x * e.hom y) = B.eval χ f (e.hom (x * y))
    rw [map_mul]

@[simp] theorem eval_restrictIntertwining (χ : B.UnramifiedCharacter)
    (f : B.principalSeries χ) (x : L) :
    BL.eval (e.character χ) (e.restrictIntertwining χ f) x = B.eval χ f (e.hom x) := rfl

/-- Translation by `e a * n`, where every conjugate of `n` by the image of `L` lies in the
unipotent radical, acts on pullbacks to `L` as translation by `a`. -/
theorem restrictIntertwining_mul (χ : B.UnramifiedCharacter) (f : B.principalSeries χ)
    (a : L) (n : G) (hn : ∀ x : L, e.hom x * n * (e.hom x)⁻¹ ∈ B.borel.U) :
    e.restrictIntertwining χ ((B.principalSeries χ).representation (e.hom a * n) f) =
      (BL.principalSeries (e.character χ)).representation a (e.restrictIntertwining χ f) := by
  apply BL.principalSeries_ext
  intro x
  change B.eval χ f (e.hom x * (e.hom a * n)) = B.eval χ f (e.hom (x * a))
  have hc := B.trivialRadical.normalizedInductionFunctor_covariant _ f
    ⟨e.hom (x * a) * n * (e.hom (x * a))⁻¹, hn (x * a)⟩ 1 (e.hom (x * a))
  have he : e.hom x * (e.hom a * n) = e.hom (x * a) * n * (e.hom (x * a))⁻¹ *
      ((1 : B.borel.M) : G) * e.hom (x * a) := by
    rw [map_mul]
    simp only [OneMemClass.coe_one, mul_one, inv_mul_cancel_right]
    group
  rw [he]
  refine hc.trans ?_
  change ((1 : ℂ) * (B.borel.halfModulus 1 : ℂ)) •
    ((χ.toMonoidHom 1 : ℂ) • B.eval χ f (e.hom (x * a))) = B.eval χ f (e.hom (x * a))
  simp

end BorelEmbedding

end Character

section Jacquet

variable {L G : Type u} [Group L] [TopologicalSpace L] [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace L] [NonarchimedeanGroup L]
  {BL : BorelData L} {B : BorelData G}

namespace BorelEmbedding

variable (e : BL.BorelEmbedding B)

/-- Every element of the unipotent radical of `G` is a product `e a * n` of the image of an
element `a` of the unipotent radical of `L` and an element `n` all of whose conjugates by the
image of `L` lie in the unipotent radical of `G`. -/
def UnipotentDecomposition : Prop :=
  ∀ u : B.borel.U, ∃ a : L, ∃ n : G, (u : G) = e.hom a * n ∧ a ∈ BL.borel.U ∧
    ∀ x : L, e.hom x * n * (e.hom x)⁻¹ ∈ B.borel.U

variable {e} in
/-- The linear map from the Jacquet module of a representation mapping to a principal series of
`G` to the Jacquet module of the pulled-back principal series of `L`. -/
def jacquetRestrictLinear (hdec : e.UnipotentDecomposition) (χ : B.UnramifiedCharacter)
    {V : SmoothRep.{0, u, u} ℂ G}
    (j : V.representation.IntertwiningMap (B.principalSeries χ).representation) :
    B.jacquet V →ₗ[ℂ] BL.jacquet (BL.principalSeries (e.character χ)) :=
  Jacquet.Localization.lift V.representation B.borel.U B.trivialRadical.theta
    (Jacquet.Localization.mk _ BL.borel.U BL.trivialRadical.theta ∘ₗ
      (e.restrictIntertwining χ).toLinearMap ∘ₗ j.toLinearMap)
    (by
      intro u v
      obtain ⟨a, n, hu, ha, hn⟩ := hdec u
      change Jacquet.Localization.mk _ _ _ (e.restrictIntertwining χ
          (j (V.representation (u : G) v))) = _
      rw [j.isIntertwining, hu, e.restrictIntertwining_mul χ _ a n hn]
      have hm := Jacquet.Localization.mk_apply_subgroup
        (BL.principalSeries (e.character χ)).representation
        BL.borel.U BL.trivialRadical.theta ⟨a, ha⟩ (e.restrictIntertwining χ (j v))
      change Jacquet.Localization.mk _ _ _ _ = _ at hm
      rw [hm]
      change (1 : ℂ) • _ = (1 : ℂ) • _
      rfl)

variable {e} in
/-- The map of Jacquet modules induced by pulling back to `L`; it is equivariant for the torus,
identified through `e`. -/
def jacquetRestrict (hdec : e.UnipotentDecomposition) (χ : B.UnramifiedCharacter)
    {V : SmoothRep.{0, u, u} ℂ G}
    (j : V.representation.IntertwiningMap (B.principalSeries χ).representation) :
    Representation.IntertwiningMap (B.jacquet V).ρ
      ((BL.jacquet (BL.principalSeries (e.character χ))).ρ.comp
        e.torusEquiv.symm.toMonoidHom) where
  toLinearMap := jacquetRestrictLinear hdec χ j
  isIntertwining' m := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨v, rfl⟩ := Jacquet.Localization.mk_surjective _ _ _ y
    change Jacquet.Localization.mk _ _ _ (e.restrictIntertwining χ
        (j (V.representation (m : G) v))) = Jacquet.Localization.mk _ _ _
          ((BL.principalSeries (e.character χ)).representation (e.torusEquiv.symm m)
            (e.restrictIntertwining χ (j v)))
    rw [j.isIntertwining, ← e.hom_torusEquiv_symm m]
    exact congrArg _
      (Representation.IntertwiningMap.isIntertwining _ _ (e.restrictIntertwining χ) _ _)

/-- If the pulled-back principal series is irreducible, and some vector of `V` maps to a
function not vanishing at `1`, the map of Jacquet modules is surjective. -/
theorem jacquetRestrict_surjective (hdec : e.UnipotentDecomposition)
    (χ : B.UnramifiedCharacter) (hirr : (BL.principalSeries (e.character χ)).IsIrreducible)
    {V : SmoothRep.{0, u, u} ℂ G}
    (j : V.representation.IntertwiningMap (B.principalSeries χ).representation)
    (hv : ∃ v, B.eval χ (j v) 1 ≠ 0) :
    Function.Surjective (jacquetRestrict hdec χ j) := by
  let _ := hirr
  let jH : Representation.IntertwiningMap (V.representation.comp e.hom)
      ((B.principalSeries χ).representation.comp e.hom) :=
    ⟨j.toLinearMap, fun x => j.isIntertwining' (e.hom x)⟩
  let g := (e.restrictIntertwining χ).comp jH
  have hg : Function.Surjective g := by
    rcases Representation.IsIrreducible.surjective_or_eq_zero g with hs | hz
    · exact hs
    · exfalso
      obtain ⟨v, hv⟩ := hv
      apply hv
      have h0 := congrArg (fun F => BL.eval (e.character χ) F 1)
        (LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap hz) v)
      change B.eval χ (j v) (e.hom 1) = 0 at h0
      rwa [map_one] at h0
  intro y
  obtain ⟨w, rfl⟩ := Jacquet.Localization.mk_surjective _ _ _ y
  obtain ⟨v, rfl⟩ := hg w
  exact ⟨Jacquet.Localization.mk _ _ _ v, rfl⟩

end BorelEmbedding

end Jacquet

/-- The trace of a group element on a representation with character factors indexed by a finite
set is the sum of the character values. -/
theorem _root_.Langlands.HasCharacterFactors.trace_eq_sum {Γ ι : Type*} [Group Γ]
    {R : Rep.{u} ℂ Γ} {ψ : ι → Γ →* ℂˣ} {S : Finset ι}
    (h : HasCharacterFactors R ψ (S : Set ι)) (g : Γ) :
    LinearMap.trace ℂ R (R.ρ g) = ∑ i ∈ S, (ψ i g : ℂ) := by
  obtain ⟨m, e, s, he⟩ := h
  rw [(s.trace_eq_sum_character _ (fun i => (he i).some) g).2]
  calc ∑ i, (ψ (e i).val g : ℂ)
      = ∑ w : (S : Set ι), (ψ w.val g : ℂ) :=
        Equiv.sum_comp e (fun w : (S : Set ι) => (ψ w.val g : ℂ))
    _ = _ := Finset.sum_coe_sort S (fun w => (ψ w g : ℂ))

section Counting

variable {L G : Type u} [Group L] [TopologicalSpace L] [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace L] [NonarchimedeanGroup L]

/-- The Jacquet character of the Weyl element `w`, as a complex-valued homomorphism. -/
def jacquetWeight (B : BorelData G) (χ : B.UnramifiedCharacter) (w : B.W) :
    B.borel.M →* ℂ :=
  (Units.coeHom ℂ).comp (B.borel.halfModulus * χ.weylCharacter w)

namespace BorelEmbedding

variable {BL : BorelData L} {B : BorelData G} (e : BL.BorelEmbedding B)

/-- If the half-modulus ratio is invariant under the Weyl group of `L`, the Jacquet characters
of the pulled-back principal series are the Jacquet characters of the images of the Weyl
elements of `L`. -/
theorem weight_apply
    (hratio : ∀ (w : BL.W) (t : BL.borel.M),
      e.halfModulusRatio (torusAction _ w t) = e.halfModulusRatio t)
    (χ : B.UnramifiedCharacter) (w : BL.W) (t : B.borel.M) :
    ((BL.borel.halfModulus * (e.character χ).weylCharacter w) (e.torusEquiv.symm t) : ℂ) =
      B.jacquetWeight χ (e.weylMap w) t := by
  set s := e.torusEquiv.symm t
  have hs : e.torusEquiv s = t := by simp [s]
  have hact : e.torusEquiv (torusAction _ w⁻¹ s) = torusAction B.borel.M (e.weylMap w)⁻¹ t := by
    rw [e.torusEquiv_torusAction, map_inv, hs]
  have hr := hratio w⁻¹ s
  have hne : (BL.borel.halfModulus s : ℂ) ≠ 0 := Units.ne_zero _
  simp only [jacquetWeight, UnramifiedCharacter.weylCharacter, character,
    MonoidHom.comp_apply, MonoidHom.mul_apply, MulEquiv.coe_toMonoidHom, Units.coeHom_apply,
    Units.val_mul] at hr ⊢
  rw [hact, hr, ← hs]
  simp only [halfModulusRatio, MonoidHom.mul_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val, hs]
  field_simp

open Classical in
/-- Through the surjection of Jacquet modules onto the Jacquet module of the irreducible
pulled-back principal series, every Jacquet character of the image of a Weyl element of `L`
occurs among the Weyl-labelled weights of `V` at least as often. -/
theorem card_filter_le [Fintype BL.W] (hdec : e.UnipotentDecomposition)
    (hratio : ∀ (w : BL.W) (t : BL.borel.M),
      e.halfModulusRatio (torusAction _ w t) = e.halfModulusRatio t)
    (χ : B.UnramifiedCharacter)
    (hJacL : BL.HasWeylWeights (e.character χ) (BL.principalSeries (e.character χ)) Set.univ)
    (hirr : (BL.principalSeries (e.character χ)).IsIrreducible)
    {V : SmoothRep.{0, u, u} ℂ G}
    (j : V.representation.IntertwiningMap (B.principalSeries χ).representation)
    (hv : ∃ v, B.eval χ (j v) 1 ≠ 0) {S : Finset B.W} (hS : B.HasWeylWeights χ V S)
    (η : B.borel.M →* ℂ) :
    (Finset.univ.filter fun w => B.jacquetWeight χ (e.weylMap w) = η).card ≤
      (S.filter fun w => B.jacquetWeight χ w = η).card := by
  classical
  obtain ⟨S', hS', hQ⟩ := HasCharacterFactors.of_surjective ((B.hasWeylWeights_iff χ V _).mp hS)
    (jacquetRestrict hdec χ j) (e.jacquetRestrict_surjective hdec χ hirr j hv)
  obtain ⟨T, rfl⟩ : ∃ T : Finset B.W, (T : Set B.W) = S' :=
    ⟨(S.finite_toSet.subset hS').toFinset, by simp⟩
  have hsum (t : B.borel.M) : ∑ w ∈ T, B.jacquetWeight χ w t =
      ∑ w ∈ Finset.univ.image e.weylMap, B.jacquetWeight χ w t +
        ∑ w ∈ (∅ : Finset B.W), B.jacquetWeight χ w t := by
    rw [Finset.sum_empty, add_zero,
      Finset.sum_image (fun a _ b _ h => e.weylMap_injective h)]
    have h1 := hQ.trace_eq_sum t
    have h2 := BL.trace_jacquet_eq_sum (S := Finset.univ) (by simpa using hJacL)
      (e.torusEquiv.symm t)
    simp only [jacquetWeight, MonoidHom.comp_apply, Units.coeHom_apply]
    rw [← h1]
    refine h2.trans ?_
    exact Finset.sum_congr rfl fun w _ => e.weight_apply hratio χ w t
  have hcard := Langlands.card_filter_eq_add_of_sum_eq (B.jacquetWeight χ) T
    (Finset.univ.image e.weylMap) ∅ hsum η
  rw [Finset.filter_empty, Finset.card_empty, add_zero, Finset.filter_image,
    Finset.card_image_of_injective _ e.weylMap_injective] at hcard
  rw [← hcard]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.coe_subset.mp hS'))

/-- If the absolute stabilizer of `χ` consists of images of Weyl elements of `L`, it is
contained in the Weyl labels of every representation mapping to the principal series with a
vector whose image does not vanish at `1`. -/
theorem absoluteStabilizer_subset [Fintype BL.W] (hdec : e.UnipotentDecomposition)
    (hratio : ∀ (w : BL.W) (t : BL.borel.M),
      e.halfModulusRatio (torusAction _ w t) = e.halfModulusRatio t)
    (χ : B.UnramifiedCharacter)
    (hJacL : BL.HasWeylWeights (e.character χ) (BL.principalSeries (e.character χ)) Set.univ)
    (hirr : (BL.principalSeries (e.character χ)).IsIrreducible)
    (hrange : χ.absoluteStabilizer ⊆ Set.range e.weylMap)
    {V : SmoothRep.{0, u, u} ℂ G}
    (j : V.representation.IntertwiningMap (B.principalSeries χ).representation)
    (hv : ∃ v, B.eval χ (j v) 1 ≠ 0) {S : Finset B.W} (hS : B.HasWeylWeights χ V S) :
    χ.absoluteStabilizer ⊆ (S : Set B.W) := by
  classical
  intro w hw
  set η := B.jacquetWeight χ w with hη
  have hle := e.card_filter_le hdec hratio χ hJacL hirr j hv hS η
  let A := (Finset.univ.image e.weylMap).filter fun w => B.jacquetWeight χ w = η
  have hA : A.card ≤ (S.filter fun w => B.jacquetWeight χ w = η).card := by
    simp only [A]
    rwa [Finset.filter_image, Finset.card_image_of_injective _ e.weylMap_injective]
  have hfib (w₁ : B.W) (h₁ : B.jacquetWeight χ w₁ = η) : w₁ ∈ χ.absoluteStabilizer := by
    intro t
    have ht := DFunLike.congr_fun h₁ t
    simp only [hη, jacquetWeight, MonoidHom.comp_apply, MonoidHom.mul_apply, Units.coeHom_apply,
      Units.val_mul] at ht
    rw [mul_left_cancel₀ (Units.ne_zero _) ht]
    exact hw t
  have hsub : S.filter (fun w => B.jacquetWeight χ w = η) ⊆ A := by
    intro w₁ h₁
    rw [Finset.mem_filter] at h₁
    obtain ⟨w', rfl⟩ := hrange (hfib w₁ h₁.2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), h₁.2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub hA
  have hwA : w ∈ A := by
    obtain ⟨w', rfl⟩ := hrange hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩
  rw [← heq] at hwA
  exact Finset.mem_coe.mpr (Finset.mem_filter.mp hwA).1

end BorelEmbedding

/-- If every element of `G` lies in `P` after right multiplication by the level, a nonzero
vector of a principal series fixed by the level does not vanish at `1`. -/
theorem eval_one_ne_zero_of_mem_fixedVectors (B : BorelData G)
    (hIw : ∀ g : G, ∃ k ∈ B.level.subgroup, g * k ∈ B.borel.P) {χ : B.UnramifiedCharacter}
    {f : B.principalSeries χ}
    (hf : f ∈ fixedVectors (B.principalSeries χ).representation B.level.subgroup)
    (hne : f ≠ 0) : B.eval χ f 1 ≠ 0 := by
  intro h1
  apply hne
  apply B.principalSeries_ext
  intro g
  obtain ⟨k, hk, hgk⟩ := hIw g
  have hfix : (B.principalSeries χ).representation k f = f :=
    (Representation.mem_invariants _ f).mp hf ⟨k, hk⟩
  have hg : B.eval χ f (g * k) = B.eval χ f g := congrArg (fun F => B.eval χ F g) hfix
  have hc := B.trivialRadical.normalizedInductionFunctor_covariant_P _ f ⟨g * k, hgk⟩ 1
  rw [mul_one] at hc
  rw [← hg]
  change B.eval χ f (g * k) = 0
  refine hc.trans ?_
  have h1' : B.trivialRadical.eval B.borel.halfModulus
      χ.smoothCharacter.toSmoothRep.representation f 1 = 0 := h1
  rw [h1', map_zero, smul_zero]
  rfl

namespace BorelEmbedding

variable {BL : BorelData L} {B : BorelData G} (e : BL.BorelEmbedding B)

/-- **Labels of the spherical subrepresentation.** Given an embedding of Borel data whose Weyl
group contains the absolute stabilizer of `χ`, along which the principal series pulls back to an
irreducible principal series with the full Weyl-labelled Jacquet weights, every spherical
constituent of the principal series of `χ` that is a subrepresentation has Weyl labels
containing the absolute stabilizer. -/
theorem exists_sphericalLabels [Finite B.W] [Fintype BL.W]
    (hU : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hIw : ∀ g : G, ∃ k ∈ B.level.subgroup, g * k ∈ B.borel.P)
    (hdec : e.UnipotentDecomposition)
    (hratio : ∀ (w : BL.W) (t : BL.borel.M),
      e.halfModulusRatio (torusAction _ w t) = e.halfModulusRatio t)
    (χ : B.UnramifiedCharacter)
    (hJ : B.HasWeylWeights χ (B.principalSeries χ) Set.univ)
    (hJacL : BL.HasWeylWeights (e.character χ) (BL.principalSeries (e.character χ)) Set.univ)
    (hirr : (BL.principalSeries (e.character χ)).IsIrreducible)
    (hrange : χ.absoluteStabilizer ⊆ Set.range e.weylMap)
    (V : SmoothRep.{0, u, u} ℂ G) (hV : B.IsSphericalConstituent χ V)
    (hsub : V.IsSubrepresentation (B.principalSeries χ)) :
    ∃ labels : Finset B.W, B.HasWeylWeights χ V labels ∧
      χ.absoluteStabilizer ⊆ (labels : Set B.W) := by
  obtain ⟨S', -, hS'⟩ := B.hasWeylWeights_of_isSubquotient hU hJ hV.2.1
  obtain ⟨T, rfl⟩ : ∃ T : Finset B.W, (T : Set B.W) = S' :=
    ⟨S'.toFinite.toFinset, by simp⟩
  refine ⟨T, hS', ?_⟩
  obtain ⟨f, hf⟩ := hsub
  have : Nontrivial (fixedVectors V.representation B.level.subgroup) :=
    Module.nontrivial_of_finrank_eq_succ hV.2.2
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : fixedVectors V.representation B.level.subgroup)
  have hv0' : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  refine e.absoluteStabilizer_subset hdec hratio χ hJacL hirr hrange (SmoothRep.hom f)
    ⟨v, B.eval_one_ne_zero_of_mem_fixedVectors hIw ?_ ?_⟩ hS'
  · rw [fixedVectors, Representation.mem_invariants]
    intro k
    have hk : V.representation k v = v := (Representation.mem_invariants _ v).mp hv k
    change (B.principalSeries χ).representation k (SmoothRep.hom f v) = SmoothRep.hom f v
    rw [← Representation.IntertwiningMap.isIntertwining, hk]
  · intro h
    apply hv0'
    apply hf
    rw [h, map_zero]

end BorelEmbedding

end Counting

/-- A linear isomorphism intertwining two representations up to nonzero scalars carries
irreducibility from the first to the second. -/
theorem _root_.Representation.isIrreducible_of_linearEquiv_smul {Γ V W : Type*} [Group Γ]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ Γ V} {σ : Representation ℂ Γ W} (T : V ≃ₗ[ℂ] W) (c : Γ → ℂ)
    (hT : ∀ g v, T (ρ g v) = c g • σ g (T v)) (hρ : ρ.IsIrreducible) : σ.IsIrreducible := by
  let pull : Subrepresentation σ → Subrepresentation ρ := fun W₂ =>
    ⟨W₂.toSubmodule.comap T.toLinearMap, fun g v hv => by
      change T (ρ g v) ∈ W₂.toSubmodule
      rw [hT]
      exact W₂.toSubmodule.smul_mem _ (W₂.apply_mem_toSubmodule g hv)⟩
  have hbot : pull ⊥ = ⊥ := by
    apply Subrepresentation.toSubmodule_injective
    change Submodule.comap T.toLinearMap ⊥ = ⊥
    rw [Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr T.injective
  have htop : pull ⊤ = ⊤ := by
    apply Subrepresentation.toSubmodule_injective
    exact Submodule.comap_top _
  have hmem (W₂ : Subrepresentation σ) (w : W) (hw : w ∈ W₂.toSubmodule) :
      T.symm w ∈ (pull W₂).toSubmodule := by
    change T (T.symm w) ∈ W₂.toSubmodule
    rwa [LinearEquiv.apply_symm_apply]
  refine { toNontrivial := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun W₂ => ?_ }
  · apply hρ.bot_ne_top
    rw [← hbot, ← htop, h]
  · rcases hρ.eq_bot_or_eq_top (pull W₂) with h | h
    · left
      apply Subrepresentation.toSubmodule_injective
      change W₂.toSubmodule = ⊥
      rw [eq_bot_iff]
      intro w hw
      have h1 := hmem W₂ w hw
      rw [h] at h1
      change T.symm w ∈ (⊥ : Submodule ℂ V) at h1
      rw [Submodule.mem_bot] at h1
      rw [Submodule.mem_bot, ← T.apply_symm_apply w, h1, map_zero]
    · right
      apply Subrepresentation.toSubmodule_injective
      change W₂.toSubmodule = ⊤
      rw [eq_top_iff]
      intro w _
      have h1 : T.symm w ∈ (pull W₂).toSubmodule := by
        rw [h]
        exact Submodule.mem_top
      have h2 : T (T.symm w) ∈ W₂.toSubmodule := h1
      rwa [LinearEquiv.apply_symm_apply] at h2

section Twist

variable {L : Type u} [Group L] [TopologicalSpace L] [LocallyCompactSpace L]
  [NonarchimedeanGroup L] (BL : BorelData L)

/-- Multiplication by a character `ν` of `L` trivial on the unipotent radical and on the level,
from the principal series of `χ₁` to that of `χ₂ = χ₁ ν`. -/
def twistFunction (ν : L →* ℂˣ) (hνU : ∀ x ∈ BL.borel.U, ν x = 1)
    (hνK : ∀ x ∈ BL.level.subgroup, ν x = 1) {χ₁ χ₂ : BL.UnramifiedCharacter}
    (h : ∀ m, χ₂.toMonoidHom m = χ₁.toMonoidHom m * ν m) (f : BL.principalSeries χ₁) :
    BL.principalSeries χ₂ :=
  BL.trivialRadical.normalizedFunctionOf _ (fun x : L => ((ν x : ℂ) * BL.eval χ₁ f x : ℂ))
    (by
      intro u m x
      have hc : BL.eval χ₁ f ((u : L) * (m : L) * x) =
          ((1 : ℂ) * (BL.borel.halfModulus m : ℂ)) • ((χ₁.toMonoidHom m : ℂ) • BL.eval χ₁ f x) :=
        BL.trivialRadical.normalizedInductionFunctor_covariant _ f u m x
      change (ν ((u : L) * (m : L) * x) : ℂ) * BL.eval χ₁ f ((u : L) * (m : L) * x) =
        ((1 : ℂ) * (BL.borel.halfModulus m : ℂ)) •
          ((χ₂.toMonoidHom m : ℂ) • ((ν x : ℂ) * BL.eval χ₁ f x))
      rw [hc, h m, map_mul, map_mul, hνU u u.2]
      simp only [smul_eq_mul, Units.val_mul, Units.val_one]
      ring)
    ((BL.trivialRadical.normalizedInductionFunctor_exists_openSubgroup _ f).choose ⊓
      BL.level.openSubgroup)
    (fun k x => by
      change (ν (x * (k : L)) : ℂ) * BL.eval χ₁ f (x * (k : L)) =
        (ν x : ℂ) * BL.eval χ₁ f x
      have hk : (k : L) ∈ BL.level.subgroup := k.2.2
      have hf : BL.eval χ₁ f (x * (k : L)) = BL.eval χ₁ f x :=
        (BL.trivialRadical.normalizedInductionFunctor_exists_openSubgroup _ f).choose_spec
          ⟨k, k.2.1⟩ x
      rw [map_mul, hνK _ hk, mul_one, hf])

@[simp] theorem eval_twistFunction (ν : L →* ℂˣ) (hνU : ∀ x ∈ BL.borel.U, ν x = 1)
    (hνK : ∀ x ∈ BL.level.subgroup, ν x = 1) {χ₁ χ₂ : BL.UnramifiedCharacter}
    (h : ∀ m, χ₂.toMonoidHom m = χ₁.toMonoidHom m * ν m) (f : BL.principalSeries χ₁) (x : L) :
    BL.eval χ₂ (BL.twistFunction ν hνU hνK h f) x = (ν x : ℂ) * BL.eval χ₁ f x := rfl

/-- Twisting by `ν` as a linear isomorphism of principal series. -/
def twistEquiv (ν : L →* ℂˣ) (hνU : ∀ x ∈ BL.borel.U, ν x = 1)
    (hνK : ∀ x ∈ BL.level.subgroup, ν x = 1) {χ₁ χ₂ : BL.UnramifiedCharacter}
    (h : ∀ m, χ₂.toMonoidHom m = χ₁.toMonoidHom m * ν m) :
    BL.principalSeries χ₁ ≃ₗ[ℂ] BL.principalSeries χ₂ where
  toFun := BL.twistFunction ν hνU hνK h
  invFun := BL.twistFunction ν⁻¹ (fun x hx => by rw [MonoidHom.inv_apply, hνU x hx, inv_one])
    (fun x hx => by rw [MonoidHom.inv_apply, hνK x hx, inv_one])
    (fun m => by rw [MonoidHom.inv_apply, h m, mul_inv_cancel_right])
  map_add' f g := BL.principalSeries_ext fun x => by
    change (ν x : ℂ) * (BL.eval χ₁ f x + BL.eval χ₁ g x) =
      (ν x : ℂ) * BL.eval χ₁ f x + (ν x : ℂ) * BL.eval χ₁ g x
    ring
  map_smul' c f := BL.principalSeries_ext fun x => by
    change (ν x : ℂ) * (c * BL.eval χ₁ f x) = c * ((ν x : ℂ) * BL.eval χ₁ f x)
    ring
  left_inv f := BL.principalSeries_ext fun x => by
    change ((ν⁻¹ x : ℂˣ) : ℂ) * ((ν x : ℂ) * BL.eval χ₁ f x) = BL.eval χ₁ f x
    rw [MonoidHom.inv_apply, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mul]
  right_inv f := BL.principalSeries_ext fun x => by
    change (ν x : ℂ) * (((ν⁻¹ x : ℂˣ) : ℂ) * BL.eval χ₂ f x) = BL.eval χ₂ f x
    rw [MonoidHom.inv_apply, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul]

/-- Irreducibility of principal series is invariant under twisting by a character of `L`
trivial on the unipotent radical and on the level. -/
theorem principalSeries_isIrreducible_of_twist (ν : L →* ℂˣ)
    (hνU : ∀ x ∈ BL.borel.U, ν x = 1) (hνK : ∀ x ∈ BL.level.subgroup, ν x = 1)
    {χ₁ χ₂ : BL.UnramifiedCharacter} (h : ∀ m, χ₂.toMonoidHom m = χ₁.toMonoidHom m * ν m)
    (hirr : (BL.principalSeries χ₁).IsIrreducible) : (BL.principalSeries χ₂).IsIrreducible :=
  Representation.isIrreducible_of_linearEquiv_smul (BL.twistEquiv ν hνU hνK h)
    (fun g => ((ν g)⁻¹ : ℂˣ))
    (fun g f => BL.principalSeries_ext fun x => by
      change (ν x : ℂ) * BL.eval χ₁ f (x * g) =
        (((ν g)⁻¹ : ℂˣ) : ℂ) * ((ν (x * g) : ℂ) * BL.eval χ₁ f (x * g))
      rw [map_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, mul_comm ((((ν g)⁻¹ : ℂˣ) : ℂ)),
        mul_assoc (ν x : ℂ), ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one])
    hirr

/-- If the absolute value of `χ` is the absolute value of a character `ν` of `L` trivial on
the unipotent radical and on the level, irreducibility of all unitary principal series of `L`
gives irreducibility of the principal series of `χ`. -/
theorem principalSeries_isIrreducible_of_unitary
    (hunit : ∀ χ' : BL.UnramifiedCharacter, χ'.IsUnitary → (BL.principalSeries χ').IsIrreducible)
    (ν : L →* ℂˣ) (hνU : ∀ x ∈ BL.borel.U, ν x = 1) (hνK : ∀ x ∈ BL.level.subgroup, ν x = 1)
    (χ : BL.UnramifiedCharacter)
    (habs : ∀ m : BL.borel.M, ‖(χ.toMonoidHom m : ℂ)‖ = ‖(ν m : ℂ)‖) :
    (BL.principalSeries χ).IsIrreducible := by
  let χu : BL.UnramifiedCharacter :=
    { toMonoidHom := χ.toMonoidHom * (ν.comp BL.borel.M.subtype)⁻¹
      trivial_on_level := by
        intro t ht
        rw [MonoidHom.mem_ker, MonoidHom.mul_apply, χ.trivial_on_level ht, one_mul,
          MonoidHom.inv_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
          hνK _ (show ((t : L)) ∈ BL.level.subgroup from ht), inv_one] }
  have hu : χu.IsUnitary := by
    intro t
    change ‖((χ.toMonoidHom t * (ν t)⁻¹ : ℂˣ) : ℂ)‖ = 1
    have hne : ‖(ν t : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Units.ne_zero _)
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, habs t]
    exact mul_inv_cancel₀ hne
  refine BL.principalSeries_isIrreducible_of_twist ν hνU hνK (χ₁ := χu) (fun m => ?_) (hunit χu hu)
  change χ.toMonoidHom m = χ.toMonoidHom m * (ν m)⁻¹ * ν m
  rw [inv_mul_cancel_right]

end Twist

end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData
