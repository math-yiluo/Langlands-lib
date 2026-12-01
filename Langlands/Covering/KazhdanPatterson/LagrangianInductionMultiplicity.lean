import Langlands.Covering.KazhdanPatterson.LagrangianInductionDecomposition
import Langlands.Covering.KazhdanPatterson.LagrangianCharacterIndependence
import Langlands.Representation.CommutatorTwistModel
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-! # Multiplicities in the induction from `H` to `G`

Kaplan–Lapid–Zou, Proposition 3.10 (2): let `(H, N)` be a special pair in `G` with central, finite
and cyclic kernel `A`, `L ≥ A` a Lagrangian subgroup of `N` and `θ` a character of `L` injective
on `A`. The coinduction from `H` to `G` of a representation `τ` of `H` that is
locally-`θ` on `L ∩ H` is isomorphic to the direct sum, over the characters `χ` of
`Z(N) = L ∩ Z_G(N)` that agree with `θ` on `L ∩ H`, of `d = [N : L] = [L : Z(N)]` copies of the
Lagrangian induction `Ind_{LH}^G τ[θ_χ]`, where `θ_χ` is a chosen character of `L` extending
`χ`. The number of these `χ` is `[Z(N) : Z(N) ∩ H]`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup

open scoped DirectSum

universe uG uV uW uI uJ

section CharacterExtensions

variable {B : Type uG} [Group B] (hB : ∀ a b : B, a * b = b * a) (C : Subgroup B)

include hB in
/-- In a commutative group, every character of a subgroup with values in `ℂˣ` extends to the
whole group. -/
theorem exists_comp_subtype_eq_of_commute (χ : C →* ℂˣ) :
    ∃ θ : B →* ℂˣ, θ.comp C.subtype = χ := by
  obtain ⟨ψ, hψ, -⟩ := Langlands.CommutatorTwistModel.exists_extend_character (E := ℂ) ⊥ C
    (fun a b => by rw [Subgroup.mem_bot, hB a b, mul_inv_cancel_right, mul_inv_cancel]) χ
    (fun n hn => by
      rw [Subgroup.mem_bot] at hn
      rw [show n = 1 from Subtype.ext hn, map_one])
  exact ⟨ψ, MonoidHom.ext hψ⟩

include hB in
/-- In a commutative group, a character with values in `ℂˣ` of a subgroup `C` of finite index has
exactly `[B : C]` extensions to the whole group. -/
theorem card_comp_subtype_eq_of_commute [C.FiniteIndex] (χ : C →* ℂˣ) :
    Nat.card {θ : B →* ℂˣ // θ.comp C.subtype = χ} = C.index := by
  obtain ⟨θ₀, hθ₀⟩ := exists_comp_subtype_eq_of_commute hB C χ
  have : C.Normal := ⟨fun n hn g => by rw [hB g n, mul_inv_cancel_right]; exact hn⟩
  let _ : CommGroup (B ⧸ C) :=
    { (inferInstance : Group (B ⧸ C)) with
      mul_comm := fun a b => by
        induction a using QuotientGroup.induction_on with | H a => ?_
        induction b using QuotientGroup.induction_on with | H b => ?_
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hB a b] }
  have := hasEnoughRootsOfUnity_complex (B ⧸ C)
  let e : {θ : B →* ℂˣ // θ.comp C.subtype = χ} ≃ (MonoidHom.domRestrictHom C ℂˣ).ker :=
    { toFun := fun θ => ⟨θ.1 * θ₀⁻¹, by
        rw [MonoidHom.mem_ker]
        refine MonoidHom.ext fun c => ?_
        have h1 : θ.1 (c : B) = χ c := DFunLike.congr_fun θ.2 c
        have h2 : θ₀ (c : B) = χ c := DFunLike.congr_fun hθ₀ c
        change θ.1 c * (θ₀ c)⁻¹ = 1
        rw [h1, h2, mul_inv_cancel]⟩
      invFun := fun φ => ⟨φ.1 * θ₀, by
        refine MonoidHom.ext fun c => ?_
        have h1 : φ.1 (c : B) = 1 := DFunLike.congr_fun (MonoidHom.mem_ker.mp φ.2) c
        have h2 : θ₀ (c : B) = χ c := DFunLike.congr_fun hθ₀ c
        change φ.1 c * θ₀ c = χ c
        rw [h1, h2, one_mul]⟩
      left_inv := fun θ => Subtype.ext (by
        change θ.1 * θ₀⁻¹ * θ₀ = θ.1
        exact inv_mul_cancel_right θ.1 θ₀)
      right_inv := fun φ => Subtype.ext (by
        change φ.1 * θ₀ * θ₀⁻¹ = φ.1
        exact mul_inv_cancel_right φ.1 θ₀) }
  rw [Nat.card_congr (e.trans (MonoidHom.domRestrictHomKerEquiv ℂˣ C).toEquiv),
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, Subgroup.index]

end CharacterExtensions

section DirectSumEquivs

variable {G : Type uG} [Group G]

/-- Reindexing a direct sum of representations along an equivalence of index types. -/
def directSumCongrLeftEquiv {ι : Type uI} {κ : Type uJ} {W : ι → Type uV}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] (ρ : ∀ i, Representation ℂ G (W i))
    (e : ι ≃ κ) :
    (Representation.directSum ρ).Equiv (Representation.directSum fun k => ρ (e.symm k)) :=
  Representation.Equiv.mk (DirectSum.lequivCongrLeft ℂ e) fun g => by
    refine LinearMap.ext fun f => DFinsupp.ext fun k => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.lequivCongrLeft_apply,
      Representation.directSum_apply, DirectSum.lmap_apply]

/-- A family of isomorphisms of representations gives an isomorphism of their direct sums. -/
def directSumEquivOfEquiv {ι : Type uI} {W : ι → Type uV} {W' : ι → Type uW}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, AddCommGroup (W' i)] [∀ i, Module ℂ (W' i)]
    {ρ : ∀ i, Representation ℂ G (W i)} {σ : ∀ i, Representation ℂ G (W' i)}
    (φ : ∀ i, (ρ i).Equiv (σ i)) :
    (Representation.directSum ρ).Equiv (Representation.directSum σ) :=
  Representation.Equiv.mk (DFinsupp.mapRange.linearEquiv fun i => (φ i).toLinearEquiv)
    fun g => by
      refine LinearMap.ext fun f => DFinsupp.ext fun i => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.directSum_apply,
        DirectSum.lmap_apply]
      exact LinearMap.congr_fun ((φ i).isIntertwining' g) (f i)

/-- A direct sum indexed by a sigma type is the iterated direct sum. -/
def directSumSigmaEquiv {ι : Type uI} [DecidableEq ι] {α : ι → Type uJ} [∀ i, DecidableEq (α i)]
    {W : ∀ i, α i → Type uV} [∀ i j, AddCommGroup (W i j)] [∀ i j, Module ℂ (W i j)]
    (ρ : ∀ i j, Representation ℂ G (W i j)) :
    (Representation.directSum fun p : Σ i, α i => ρ p.1 p.2).Equiv
      (Representation.directSum fun i => Representation.directSum fun j => ρ i j) :=
  Representation.Equiv.mk (DirectSum.sigmaLcurryEquiv ℂ) fun g => by
    refine LinearMap.ext fun f => DFinsupp.ext fun i => DFinsupp.ext fun j => ?_
    rfl

end DirectSumEquivs

section Lagrangian

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
  {L : Subgroup G} (hLN : L ≤ N) (hLag : IsLagrangian (L.subgroupOf N)) (θ : L →* ℂˣ)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

include hLN hLag in
/-- The Lagrangian subgroup `L` is commutative. -/
theorem mul_comm_of_isLagrangian (x y : L) : x * y = y * x :=
  (commute_of_le_centralizer_self L (le_centralizer_self_of_isLagrangian hLN hLag) x y).eq

include hLN hLag in
/-- `L ∩ Z_G(N)` is the centre `Z(N) = N ∩ Z_G(N)` of `N`, read in `G`. -/
theorem map_subtype_centralizer_subgroupOf :
    ((centralizer (N : Set G)).subgroupOf L).map L.subtype = (center N).map N.subtype := by
  rw [subgroupOf_map_subtype, map_subtype_center]
  exact le_antisymm (fun x hx => ⟨hLN hx.2, hx.1⟩) fun x hx =>
    ⟨hx.2, mem_of_mem_center_of_isLagrangian hLag hx.1 fun n hn =>
      Subgroup.mem_centralizer_iff.mp hx.2 n hn⟩

include h hLN in
/-- An element of `L ∩ H` commutes with every element of `N`. -/
theorem IsSpecialPair.mem_centralizer_of_mem_inf (z : L) (hz : (z : G) ∈ H) :
    (z : G) ∈ centralizer (N : Set G) :=
  h.inf_le_centralizer_right ⟨hz, hLN z.2⟩

include h hLN in
/-- A character of `L` whose restriction to `Z(N) = L ∩ Z_G(N)` agrees with `θ` on `L ∩ H` agrees
with `θ` on `L ∩ H`. -/
theorem IsSpecialPair.eqOn_inf_of_comp_subtype_eq
    {χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ}
    (hχ : ∀ z : (centralizer (N : Set G)).subgroupOf L, ((z : L) : G) ∈ H → χ z = θ z)
    {θ' : L →* ℂˣ} (hθ' : θ'.comp ((centralizer (N : Set G)).subgroupOf L).subtype = χ)
    (z : L) (hz : (z : G) ∈ H) : θ' z = θ z :=
  (DFunLike.congr_fun hθ' ⟨z, mem_subgroupOf.mpr (h.mem_centralizer_of_mem_inf hLN z hz)⟩).trans
    (hχ _ hz)

/-- The characters of `L` agreeing with `θ` on `L ∩ H` are parametrized by their restriction
`χ` to `Z(N) = L ∩ Z_G(N)`, which agrees with `θ` on `L ∩ H`, together with an extension of `χ`
to `L`. -/
def IsSpecialPair.lagrangianCharacterSigmaEquiv :
    {θ' : L →* ℂˣ // ∀ z : L, (z : G) ∈ H → θ' z = θ z} ≃
      Σ χ : {χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ //
          ∀ z : (centralizer (N : Set G)).subgroupOf L, ((z : L) : G) ∈ H → χ z = θ z},
        {θ' : L →* ℂˣ // θ'.comp ((centralizer (N : Set G)).subgroupOf L).subtype = χ.1} where
  toFun θ' := ⟨⟨θ'.1.comp ((centralizer (N : Set G)).subgroupOf L).subtype,
    fun z hz => θ'.2 z hz⟩, θ'.1, rfl⟩
  invFun p := ⟨p.2.1, h.eqOn_inf_of_comp_subtype_eq hLN θ p.1.2 p.2.2⟩
  left_inv _ := rfl
  right_inv p := Sigma.subtype_ext (Subtype.ext p.2.2) rfl

include h hLN in
/-- `Z(N) = L ∩ Z_G(N)` has finite index in `L`, since it contains `L ∩ H` and `H` has finite
index in `G`. -/
theorem IsSpecialPair.finiteIndex_centralizer_subgroupOf :
    ((centralizer (N : Set G)).subgroupOf L).FiniteIndex := by
  have := h.finiteIndex
  exact Subgroup.finiteIndex_of_le (H := H.subgroupOf L) fun x hx =>
    mem_subgroupOf.mpr (h.mem_centralizer_of_mem_inf hLN x (mem_subgroupOf.mp hx))

include hLN hLag in
/-- Every character of `Z(N) = L ∩ Z_G(N)` extends to a character of `L`. -/
theorem exists_comp_centralizer_subtype_eq
    (χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ) :
    ∃ θ' : L →* ℂˣ, θ'.comp ((centralizer (N : Set G)).subgroupOf L).subtype = χ :=
  exists_comp_subtype_eq_of_commute (mul_comm_of_isLagrangian hLN hLag) _ χ

include h hLN hLag in
/-- The characters of `Z(N) = L ∩ Z_G(N)` that agree with `θ` on `L ∩ H` are `[Z(N) : L ∩ H]` in
number. -/
theorem IsSpecialPair.card_centralizer_character_eqOn_inf :
    Nat.card {χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ //
        ∀ z : (centralizer (N : Set G)).subgroupOf L, ((z : L) : G) ∈ H → χ z = θ z} =
      (H.subgroupOf L).relIndex ((centralizer (N : Set G)).subgroupOf L) := by
  have := h.finiteIndex
  set Z := (centralizer (N : Set G)).subgroupOf L
  set C := (H.subgroupOf L).subgroupOf Z
  have hZ : ∀ a b : Z, a * b = b * a := fun a b =>
    Subtype.ext (mul_comm_of_isLagrangian hLN hLag a b)
  have e : {χ : Z →* ℂˣ // ∀ z : Z, ((z : L) : G) ∈ H → χ z = θ z} ≃
      {χ : Z →* ℂˣ // χ.comp C.subtype = θ.comp (Z.subtype.comp C.subtype)} :=
    Equiv.subtypeEquivRight fun χ =>
      ⟨fun hχ => MonoidHom.ext fun c => hχ c (mem_subgroupOf.mp (mem_subgroupOf.mp c.2)),
        fun hχ z hz => DFunLike.congr_fun hχ ⟨z, mem_subgroupOf.mpr (mem_subgroupOf.mpr hz)⟩⟩
  rw [Nat.card_congr e, card_comp_subtype_eq_of_commute hZ C]
  rfl

variable (hAL : A ≤ L) (hθ : Function.Injective (θ.comp (Subgroup.inclusion hAL)))

include h hθ in
/-- A character of `L` agreeing with `θ` on `L ∩ H` is injective on `A ≤ L ∩ H` when `θ` is. -/
theorem IsSpecialPair.injective_comp_inclusion_of_eqOn_inf {θ' : L →* ℂˣ}
    (hθ' : ∀ z : L, (z : G) ∈ H → θ' z = θ z) :
    Function.Injective (θ'.comp (Subgroup.inclusion hAL)) := by
  have he : θ'.comp (Subgroup.inclusion hAL) = θ.comp (Subgroup.inclusion hAL) :=
    MonoidHom.ext fun a => hθ' _ (h.le_left a.2)
  rw [he]
  exact hθ

include h hLN hLag in
/-- A character of `Z(N) = L ∩ Z_G(N)` has finitely many extensions to `L`. -/
theorem IsSpecialPair.finite_comp_centralizer_subtype_eq
    (χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ) :
    Finite {θ' : L →* ℂˣ // θ'.comp ((centralizer (N : Set G)).subgroupOf L).subtype = χ} := by
  have := h.finiteIndex_centralizer_subgroupOf hLN
  refine Nat.finite_of_card_ne_zero ?_
  rw [card_comp_subtype_eq_of_commute (mul_comm_of_isLagrangian hLN hLag) _ χ]
  exact FiniteIndex.index_ne_zero

variable (hAc : A ≤ center G) [IsCyclic A] [Finite A]

include h hLN hLag hAc in
/-- `[L : Z(N)] = [N : L]`, where `Z(N) = L ∩ Z_G(N)`; by `index_center_eq_sq` this common value
`d` satisfies `[N : Z(N)] = d²`. -/
theorem IsSpecialPair.index_centralizer_subgroupOf_eq :
    ((centralizer (N : Set G)).subgroupOf L).index = (L.subgroupOf N).index := by
  have e : (centralizer (N : Set G)).subgroupOf L =
      ((center N).subgroupOf (L.subgroupOf N)).comap
        (Subgroup.subgroupOfEquivOfLe hLN).symm.toMonoidHom := by
    ext x
    rw [mem_subgroupOf, mem_comap, mem_subgroupOf, mem_centralizer_iff, mem_center_iff]
    constructor
    · intro hx n
      exact Subtype.ext (hx n n.2)
    · intro hx n hn
      exact congrArg Subtype.val (hx ⟨n, hn⟩)
  rw [e, index_comap_of_surjective _ (Subgroup.subgroupOfEquivOfLe hLN).symm.surjective]
  change (center N).relIndex (L.subgroupOf N) = _
  rw [relIndex_center_eq_index_centralizer (h.isHeisenbergType hAc) hLag.center_le, hLag]

include h hLN hLag hAc in
/-- A character `χ` of `Z(N) = L ∩ Z_G(N)` has exactly `d = [N : L]` extensions to `L`. -/
theorem IsSpecialPair.card_comp_centralizer_subtype_eq
    (χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ) :
    Nat.card {θ' : L →* ℂˣ // θ'.comp ((centralizer (N : Set G)).subgroupOf L).subtype = χ} =
      (L.subgroupOf N).index := by
  have := h.finiteIndex_centralizer_subgroupOf hLN
  rw [card_comp_subtype_eq_of_commute (mul_comm_of_isLagrangian hLN hLag) _ χ,
    h.index_centralizer_subgroupOf_eq hLN hLag hAc]


open scoped Classical in
include hAc hθ in
/-- Kaplan–Lapid–Zou, Proposition 3.10 (2): let `A ≤ L` be central, finite and cyclic and `θ`
injective on `A`, and choose for each character `χ` of `Z(N) = L ∩ Z_G(N)` that agrees with `θ`
on `L ∩ H` a character `ext χ` of `L` extending it. For every representation `τ` of `H` that is
locally-`θ` on `L ∩ H`, `Ind_H^G τ` is isomorphic to the direct sum over these `χ` of the direct
sum, over the characters of `L` extending `χ`, of copies of `Ind_{LH}^G τ[ext χ]`. -/
def coindLagrangianInductionMultiplicityEquiv
    (ext : {χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ //
      ∀ z : (centralizer (N : Set G)).subgroupOf L, ((z : L) : G) ∈ H → χ z = θ z} → L →* ℂˣ)
    (hext : ∀ χ, (ext χ).comp ((centralizer (N : Set G)).subgroupOf L).subtype = χ.1)
    (τ : Representation ℂ H V) (hτ : LocallyCharacterCompatible L H θ τ) :
    (τ.coind H.subtype).Equiv
      (Representation.directSum fun χ : {χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ //
          ∀ z : (centralizer (N : Set G)).subgroupOf L, ((z : L) : G) ∈ H → χ z = θ z} =>
        Representation.directSum fun _ : {θ' : L →* ℂˣ //
            θ'.comp ((centralizer (N : Set G)).subgroupOf L).subtype = χ.1} =>
          lagrangianInduction h hLN hLag (ext χ) τ
            (hτ.congr (h.eqOn_inf_of_comp_subtype_eq hLN θ χ.2 (hext χ)))) :=
  ((coindLagrangianInductionEquiv h hLN hLag θ τ hτ).trans
    (directSumCongrLeftEquiv _ (h.lagrangianCharacterSigmaEquiv hLN θ))).trans
    ((directSumEquivOfEquiv fun p =>
      lagrangianInductionEquivOfEqOn h hLN hLag p.2.1 (ext p.1) hAL
        (h.injective_comp_inclusion_of_eqOn_inf θ hAL hθ
          (h.eqOn_inf_of_comp_subtype_eq hLN θ p.1.2 p.2.2)) hAc
        (fun z hz => by
          have hz' : z ∈ (centralizer (N : Set G)).subgroupOf L := mem_subgroupOf.mpr hz
          exact (DFunLike.congr_fun (hext p.1) ⟨z, hz'⟩).trans
            (DFunLike.congr_fun p.2.2 ⟨z, hz'⟩).symm)
        τ (hτ.congr (h.eqOn_inf_of_comp_subtype_eq hLN θ p.1.2 p.2.2))).trans
      (directSumSigmaEquiv fun χ (_ : {θ' : L →* ℂˣ //
            θ'.comp ((centralizer (N : Set G)).subgroupOf L).subtype = χ.1}) =>
          lagrangianInduction h hLN hLag (ext χ) τ
            (hτ.congr (h.eqOn_inf_of_comp_subtype_eq hLN θ χ.2 (hext χ)))))

open scoped Classical in
include hAc hθ in
/-- Kaplan–Lapid–Zou, Proposition 3.10 (2), with the multiplicity made explicit: in the setting of
`coindLagrangianInductionMultiplicityEquiv`, `Ind_H^G τ` is isomorphic to the direct sum over the
characters `χ` of `Z(N)` agreeing with `θ` on `L ∩ H` of `d = [N : L]` copies of
`Ind_{LH}^G τ[ext χ]`; here `[N : Z(N)] = d²` by `index_center_eq_sq`. -/
def coindLagrangianInductionFinEquiv
    (ext : {χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ //
      ∀ z : (centralizer (N : Set G)).subgroupOf L, ((z : L) : G) ∈ H → χ z = θ z} → L →* ℂˣ)
    (hext : ∀ χ, (ext χ).comp ((centralizer (N : Set G)).subgroupOf L).subtype = χ.1)
    (τ : Representation ℂ H V) (hτ : LocallyCharacterCompatible L H θ τ) :
    (τ.coind H.subtype).Equiv
      (Representation.directSum fun χ : {χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ //
          ∀ z : (centralizer (N : Set G)).subgroupOf L, ((z : L) : G) ∈ H → χ z = θ z} =>
        Representation.directSum fun _ : Fin (L.subgroupOf N).index =>
          lagrangianInduction h hLN hLag (ext χ) τ
            (hτ.congr (h.eqOn_inf_of_comp_subtype_eq hLN θ χ.2 (hext χ)))) :=
  (coindLagrangianInductionMultiplicityEquiv h hLN hLag θ hAL hθ hAc ext hext τ hτ).trans
    (directSumEquivOfEquiv fun χ : {χ : (centralizer (N : Set G)).subgroupOf L →* ℂˣ //
        ∀ z : (centralizer (N : Set G)).subgroupOf L, ((z : L) : G) ∈ H → χ z = θ z} =>
      directSumCongrLeftEquiv (fun _ => lagrangianInduction h hLN hLag (ext χ) τ
          (hτ.congr (h.eqOn_inf_of_comp_subtype_eq hLN θ χ.2 (hext χ))))
        (@Finite.equivFinOfCardEq _ (h.finite_comp_centralizer_subtype_eq hLN hLag χ.1) _
          (h.card_comp_centralizer_subtype_eq hLN hLag hAc χ.1)))

end Lagrangian

end Langlands.KazhdanPatterson
