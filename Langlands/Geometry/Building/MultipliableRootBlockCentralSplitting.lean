import Langlands.Geometry.Building.KPMultipliableRootBlockIsomorphism
import Langlands.Geometry.Building.MoyPrasadBlockExchange
import Langlands.GroupScheme.Rational.RootSubgroupMultipleInclusion

/-! # Root blocks of multipliable roots: the group side

Let `a` be a relative root with `2a` a relative root and `0 < r ≤ s ≤ 2r`. Two elements of
`U_{a,x,r}` with the same image in `U_a(F)/U_{2a}(F)` differ by an element of
`U_{a,x,r} ∩ U_{2a}(F) = U_{2a,x,2r}` (axiom V 4), and `U_{2a,x,2r} ⊆ U_{2a,x,s}`. So the
ambiguity in writing an element of the root block `U_{a,x,r}U_{2a,x,r}` as a product `u w` with
`u ∈ U_{a,x,r}` and `w ∈ U_{2a,x,r}` disappears modulo the block `U_{a,x,s}U_{2a,x,s}`. Under the
apartment axioms, this module turns this observation into the Moy–Prasad isomorphism of the
root block for any `LieFiltrationData` whose root-block lattices are `θV(U_{a,x,t}) +
θW(U_{2a,x,t})`. Here `θV` is additive on `U_a(F)` with kernel `U_{2a}(F)`, `θW` is additive and
injective on `U_{2a}(F)`, and the values of `θV` on `U_a(F)` and of `θW` on `U_{2a}(F)` meet
only in `0`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

/-- A root-block quotient homomorphism with its value on every two-factor representative. -/
def HasMoyPrasadQuotientIsoOnProducts {Γ M : Type*} [Group Γ] [AddCommGroup M]
    (A B H₁ H₂ : Subgroup Γ) (g₁ g₂ : AddSubgroup M) (θV θW : Γ → M) : Prop :=
  ∃ φ : H₁ →* Multiplicative (g₁ ⧸ g₂.addSubgroupOf g₁),
    Function.Surjective φ ∧ φ.ker = H₂.subgroupOf H₁ ∧
    ∀ (h : H₁) (a : Γ) (_ : a ∈ A) (b : Γ) (_ : b ∈ B) (_ : a * b = (h : Γ))
      (hX : θV a + θW b ∈ g₁),
      φ h = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨θV a + θW b, hX⟩)

/-- **Moy–Prasad quotients of central products.** Let `W ≤ U` be subgroups of a group with `W`
commuting with `U`, and let `H₁ = A₁B₁ ⊇ H₂ = A₂B₂` with `A₂ ≤ A₁ ≤ U` and `B₂ ≤ B₁ ≤ W`. Let
`θV` be additive on `U` with kernel `W` there, and `θW` additive and injective on `W`, with
`θV(U) ∩ θW(W) = 0`. If `A₁ ∩ W ⊆ B₂` and `gᵢ = θV(Aᵢ) + θW(Bᵢ)`, then `H₁/H₂ ≅ g₁/g₂`. The
isomorphism sends `a b` to the class of `θV(a) + θW(b)`. -/
theorem hasMoyPrasadQuotientIsoOnProducts_of_centralProduct {Γ M : Type*} [Group Γ] [AddCommGroup M]
    {U W A₁ A₂ B₁ B₂ H₁ H₂ : Subgroup Γ} {g₁ g₂ : AddSubgroup M} (θV θW : Γ → M)
    (hA₁ : A₁ ≤ U) (hA₂ : A₂ ≤ A₁) (hB₁ : B₁ ≤ W) (hB₂ : B₂ ≤ B₁)
    (hcomm : ∀ w ∈ W, ∀ u ∈ U, Commute w u)
    (hint : ∀ g ∈ A₁, g ∈ W → g ∈ B₂)
    (hV : ∀ g ∈ U, ∀ h ∈ U, θV (g * h) = θV g + θV h)
    (hVker : ∀ g ∈ U, θV g = 0 ↔ g ∈ W)
    (hW : ∀ g ∈ W, ∀ h ∈ W, θW (g * h) = θW g + θW h)
    (hWinj : ∀ g ∈ W, θW g = 0 → g = 1)
    (hdisj : ∀ g ∈ U, ∀ w ∈ W, θV g + θW w = 0 → θW w = 0)
    (hH₁ : ∀ g, g ∈ H₁ ↔ ∃ a ∈ A₁, ∃ b ∈ B₁, a * b = g)
    (hH₂ : ∀ g, g ∈ H₂ ↔ ∃ a ∈ A₂, ∃ b ∈ B₂, a * b = g)
    (hg₁ : ∀ X, X ∈ g₁ ↔ ∃ a ∈ A₁, ∃ b ∈ B₁, θV a + θW b = X)
    (hg₂ : ∀ X, X ∈ g₂ ↔ ∃ a ∈ A₂, ∃ b ∈ B₂, θV a + θW b = X) :
    HasMoyPrasadQuotientIsoOnProducts A₁ B₁ H₁ H₂ g₁ g₂ θV θW := by
  -- elementary facts on the two coordinates
  have hV1 : θV 1 = 0 := by
    have h := hV 1 U.one_mem 1 U.one_mem
    rw [mul_one] at h
    exact left_eq_add.mp h
  have hW1 : θW 1 = 0 := by
    have h := hW 1 W.one_mem 1 W.one_mem
    rw [mul_one] at h
    exact left_eq_add.mp h
  have hVinv : ∀ g ∈ U, θV g⁻¹ = -θV g := by
    intro g hg
    have h := hV g⁻¹ (U.inv_mem hg) g hg
    rw [inv_mul_cancel, hV1] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hWinv : ∀ g ∈ W, θW g⁻¹ = -θW g := by
    intro g hg
    have h := hW g⁻¹ (W.inv_mem hg) g hg
    rw [inv_mul_cancel, hW1] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  -- the value of a decomposition is well defined modulo `g₂`
  have hwell : ∀ a ∈ A₁, ∀ b ∈ B₁, ∀ a' ∈ A₁, ∀ b' ∈ B₁, a * b = a' * b' →
      (θV a + θW b) - (θV a' + θW b') ∈ g₂ := by
    intro a ha b hb a' ha' b' hb' heq
    have hc : a'⁻¹ * a = b' * b⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← heq, mul_inv_cancel_right]
    have hcA : a'⁻¹ * a ∈ A₁ := A₁.mul_mem (A₁.inv_mem ha') ha
    have hcW : a'⁻¹ * a ∈ W := by
      rw [hc]
      exact W.mul_mem (hB₁ hb') (W.inv_mem (hB₁ hb))
    have hcB : a'⁻¹ * a ∈ B₂ := hint _ hcA hcW
    have hVa : θV a = θV a' := by
      have h := hV a' (hA₁ ha') (a'⁻¹ * a) (hA₁ hcA)
      rw [mul_inv_cancel_left, (hVker _ (hA₁ hcA)).2 hcW, add_zero] at h
      exact h
    have hWb : θW b' = θW (a'⁻¹ * a) + θW b := by
      rw [← hW _ hcW b (hB₁ hb), hc, inv_mul_cancel_right]
    rw [hVa, hWb]
    have : θV a' + θW b - (θV a' + (θW (a'⁻¹ * a) + θW b)) = θW (a'⁻¹ * a)⁻¹ := by
      rw [hWinv _ hcW]
      abel
    rw [this]
    exact (hg₂ _).2 ⟨1, A₂.one_mem, (a'⁻¹ * a)⁻¹, B₂.inv_mem hcB, by rw [hV1, zero_add]⟩
  -- the chosen decomposition of an element of `H₁`
  have hdec : ∀ h : H₁, ∃ p : Γ × Γ, p.1 ∈ A₁ ∧ p.2 ∈ B₁ ∧ p.1 * p.2 = h := by
    intro h
    obtain ⟨a, ha, b, hb, hab⟩ := (hH₁ h).1 h.2
    exact ⟨(a, b), ha, hb, hab⟩
  choose p hpA hpB hp using hdec
  have hmem : ∀ h : H₁, θV (p h).1 + θW (p h).2 ∈ g₁ :=
    fun h => (hg₁ _).2 ⟨_, hpA h, _, hpB h, rfl⟩
  let q : H₁ → g₁ ⧸ g₂.addSubgroupOf g₁ := fun h =>
    QuotientAddGroup.mk ⟨θV (p h).1 + θW (p h).2, hmem h⟩
  -- any decomposition computes `q`
  have hq : ∀ (h : H₁) (a : Γ) (ha : a ∈ A₁) (b : Γ) (hb : b ∈ B₁) (hab : a * b = h),
      q h = QuotientAddGroup.mk ⟨θV a + θW b, (hg₁ _).2 ⟨a, ha, b, hb, rfl⟩⟩ := by
    intro h a ha b hb hab
    simp only [q]
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    have := hwell a ha b hb (p h).1 (hpA h) (p h).2 (hpB h) (hab.trans (hp h).symm)
    convert this using 1
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    abel
  have hq_mul : ∀ g h : H₁, q (g * h) = q g + q h := by
    intro g h
    have hcomm' := hcomm (p g).2 (hB₁ (hpB g)) (p h).1 (hA₁ (hpA h))
    have hprod : ((p g).1 * (p h).1) * ((p g).2 * (p h).2) = ((g * h : H₁) : Γ) := by
      rw [Subgroup.coe_mul, ← hp g, ← hp h]
      calc ((p g).1 * (p h).1) * ((p g).2 * (p h).2)
          = (p g).1 * ((p h).1 * (p g).2) * (p h).2 := by group
        _ = (p g).1 * ((p g).2 * (p h).1) * (p h).2 := by rw [hcomm'.eq]
        _ = (p g).1 * (p g).2 * ((p h).1 * (p h).2) := by group
    rw [hq (g * h) _ (A₁.mul_mem (hpA g) (hpA h)) _ (B₁.mul_mem (hpB g) (hpB h)) hprod]
    simp only [q]
    rw [← QuotientAddGroup.mk_add]
    congr 1
    ext
    simp only [AddSubgroup.coe_add]
    rw [hV _ (hA₁ (hpA g)) _ (hA₁ (hpA h)), hW _ (hB₁ (hpB g)) _ (hB₁ (hpB h))]
    abel
  have hq_one : q 1 = 0 := by
    have h1 := hq_mul 1 1
    rw [mul_one] at h1
    have : q 1 + q 1 = q 1 + 0 := by rw [← h1, add_zero]
    exact add_left_cancel this
  refine ⟨{ toFun := fun h => Multiplicative.ofAdd (q h)
            map_one' := by simp only [hq_one, ofAdd_zero]
            map_mul' := fun g h => by simp only [hq_mul, ofAdd_add] }, ?_, ?_, ?_⟩
  · -- surjectivity
    intro z
    obtain ⟨⟨X, hX⟩, hz⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd z)
    obtain ⟨a, ha, b, hb, rfl⟩ := (hg₁ X).1 hX
    have habH : a * b ∈ H₁ := (hH₁ _).2 ⟨a, ha, b, hb, rfl⟩
    refine ⟨⟨a * b, habH⟩, ?_⟩
    change Multiplicative.ofAdd (q ⟨a * b, habH⟩) = z
    rw [hq ⟨a * b, habH⟩ a ha b hb rfl, ← ofAdd_toAdd z, ← hz]
  · -- the kernel
    ext h
    simp only [MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.mem_subgroupOf]
    rw [ofAdd_eq_one]
    simp only [q, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    constructor
    · intro hker
      obtain ⟨a, ha, b, hb, hab⟩ := (hg₂ _).1 hker
      set a₀ := (p h).1
      set b₀ := (p h).2
      have ha₀ : a₀ ∈ A₁ := hpA h
      have hb₀ : b₀ ∈ B₁ := hpB h
      have haU : a ∈ U := hA₁ (hA₂ ha)
      have hbW : b ∈ W := hB₁ (hB₂ hb)
      have hsum : θV (a⁻¹ * a₀) + θW (b⁻¹ * b₀) = 0 := by
        rw [hV _ (U.inv_mem haU) _ (hA₁ ha₀), hW _ (W.inv_mem hbW) _ (hB₁ hb₀),
          hVinv _ haU, hWinv _ hbW]
        have : θV a₀ + θW b₀ = θV a + θW b := by
          rw [hab]
        rw [neg_add_eq_sub, neg_add_eq_sub, sub_add_sub_comm, this, sub_self]
      have hcU : a⁻¹ * a₀ ∈ U := U.mul_mem (U.inv_mem haU) (hA₁ ha₀)
      have hdW : b⁻¹ * b₀ ∈ W := W.mul_mem (W.inv_mem hbW) (hB₁ hb₀)
      have hWzero := hdisj _ hcU _ hdW hsum
      have hd1 : b⁻¹ * b₀ = 1 := hWinj _ hdW hWzero
      have hVzero : θV (a⁻¹ * a₀) = 0 := by rw [← hsum, hWzero, add_zero]
      have hcW : a⁻¹ * a₀ ∈ W := (hVker _ hcU).1 hVzero
      have hcB : a⁻¹ * a₀ ∈ B₂ := hint _ (A₁.mul_mem (A₁.inv_mem (hA₂ ha)) ha₀) hcW
      have hb₀B : b₀ = b := by
        rw [← mul_left_cancel_iff (a := b⁻¹), hd1, inv_mul_cancel]
      refine (hH₂ h).2 ⟨a, ha, (a⁻¹ * a₀) * b₀, B₂.mul_mem hcB (hb₀B ▸ hb), ?_⟩
      rw [← mul_assoc, mul_inv_cancel_left]
      exact hp h
    · intro hh
      obtain ⟨a, ha, b, hb, hab⟩ := (hH₂ h).1 hh
      have := hwell (p h).1 (hpA h) (p h).2 (hpB h) a (hA₂ ha) b (hB₂ hb) ((hp h).trans hab.symm)
      have hmem₂ : θV a + θW b ∈ g₂ := (hg₂ _).2 ⟨a, ha, b, hb, rfl⟩
      have := g₂.add_mem this hmem₂
      simpa only [sub_add_cancel] using this
  · intro h a ha b hb hab hX
    exact congrArg Multiplicative.ofAdd (hq h a ha b hb hab)

/-- The quotient isomorphism furnished by the central-product calculation. -/
theorem hasMoyPrasadQuotientIso_of_centralProduct {Γ M : Type*} [Group Γ] [AddCommGroup M]
    {U W A₁ A₂ B₁ B₂ H₁ H₂ : Subgroup Γ} {g₁ g₂ : AddSubgroup M} (θV θW : Γ → M)
    (hA₁ : A₁ ≤ U) (hA₂ : A₂ ≤ A₁) (hB₁ : B₁ ≤ W) (hB₂ : B₂ ≤ B₁)
    (hcomm : ∀ w ∈ W, ∀ u ∈ U, Commute w u)
    (hint : ∀ g ∈ A₁, g ∈ W → g ∈ B₂)
    (hV : ∀ g ∈ U, ∀ h ∈ U, θV (g * h) = θV g + θV h)
    (hVker : ∀ g ∈ U, θV g = 0 ↔ g ∈ W)
    (hW : ∀ g ∈ W, ∀ h ∈ W, θW (g * h) = θW g + θW h)
    (hWinj : ∀ g ∈ W, θW g = 0 → g = 1)
    (hdisj : ∀ g ∈ U, ∀ w ∈ W, θV g + θW w = 0 → θW w = 0)
    (hH₁ : ∀ g, g ∈ H₁ ↔ ∃ a ∈ A₁, ∃ b ∈ B₁, a * b = g)
    (hH₂ : ∀ g, g ∈ H₂ ↔ ∃ a ∈ A₂, ∃ b ∈ B₂, a * b = g)
    (hg₁ : ∀ X, X ∈ g₁ ↔ ∃ a ∈ A₁, ∃ b ∈ B₁, θV a + θW b = X)
    (hg₂ : ∀ X, X ∈ g₂ ↔ ∃ a ∈ A₂, ∃ b ∈ B₂, θV a + θW b = X) :
    HasMoyPrasadQuotientIso H₁ H₂ g₁ g₂ := by
  obtain ⟨φ, hφ, hker, _⟩ := hasMoyPrasadQuotientIsoOnProducts_of_centralProduct θV θW
    hA₁ hA₂ hB₁ hB₂ hcomm hint hV hVker hW hWinj hdisj hH₁ hH₂ hg₁ hg₂
  exact ⟨φ, hφ, hker⟩

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

/-- `U_{2a}(F) ⊆ U_a(F)`. -/
theorem rootGroupPoints_two_nsmul_le (a : characterLattice P.S) :
    rootGroupPoints P.i (2 • a) ≤ rootGroupPoints P.i a :=
  fun _ hg => RelativeRoot.double_subgroup_le P.i a (Over.mk (𝟙 _)) hg

/-- **Axiom V 4 on filtrations.** If `a` and `2a` are relative roots, then
`U_{a,x,r} ∩ U_{2a}(F) = U_{2a,x,2r}`. -/
theorem mem_filtration_two_nsmul_iff (x : P.Apartment) {a : characterLattice P.S}
    (ha : a ∈ relativeRoots P.i) (h2a : 2 • a ∈ relativeRoots P.i) (r : ℝ)
    {g : rationalPoints G} (hg : g ∈ rootGroupPoints P.i (2 • a)) :
    g ∈ P.filtration x a r ↔ g ∈ P.filtration x (2 • a) (2 * r) := by
  rw [KPApartmentData.mem_filtration, KPApartmentData.mem_filtration,
    x.isValuation.double a ha h2a g hg]
  refine ⟨fun h => ⟨hg, ?_⟩, fun h => ⟨P.rootGroupPoints_two_nsmul_le a hg, ?_⟩⟩
  · have h2 := h.2
    induction hv : x.val a g using WithTop.recTopCoe with
    | top => rw [two_nsmul, WithTop.top_add]; exact le_top
    | coe t =>
      rw [hv, WithTop.coe_le_coe] at h2
      rw [two_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe]
      linarith
  · have h2 := h.2
    induction hv : x.val a g using WithTop.recTopCoe with
    | top => exact le_top
    | coe t =>
      rw [hv, two_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe] at h2
      rw [WithTop.coe_le_coe]
      linarith

/-- **Root blocks of multipliable roots from Lie coordinates.** Assume the apartment axioms, let
`a` be a relative root with `2a` a relative root, and let `L` be a `LieFiltrationData`. Let `θV` be additive on `U_a(F)` with
kernel `U_{2a}(F)` there, `θW` additive and injective on `U_{2a}(F)`, and
`θV(U_a(F)) ∩ θW(U_{2a}(F)) = 0`. If for every depth `t > 0` the lattice
`u_{a,x,t} + u_{2a,x,t}` of `L` is `θV(U_{a,x,t}) + θW(U_{2a,x,t})`, then for `0 < r ≤ s ≤ 2r`
the quotient of the root block `U_{a,x,r}U_{2a,x,r}` by the block at depth `s` is isomorphic to
the quotient of the lattices of `L`. -/
theorem multipliableRootBlock_hasMoyPrasadQuotientIso (hP : P.SatisfiesApartmentAxioms)
    (L : P.LieFiltrationData) (x : P.Apartment) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∈ relativeRoots P.i) (θV θW : rationalPoints G → GenericLie 𝒪[F] G)
    (hV : ∀ g ∈ rootGroupPoints P.i α.1, ∀ h ∈ rootGroupPoints P.i α.1,
      θV (g * h) = θV g + θV h)
    (hVker : ∀ g ∈ rootGroupPoints P.i α.1, θV g = 0 ↔ g ∈ rootGroupPoints P.i (2 • α.1))
    (hW : ∀ g ∈ rootGroupPoints P.i (2 • α.1), ∀ h ∈ rootGroupPoints P.i (2 • α.1),
      θW (g * h) = θW g + θW h)
    (hWinj : ∀ g ∈ rootGroupPoints P.i (2 • α.1), θW g = 0 → g = 1)
    (hdisj : ∀ g ∈ rootGroupPoints P.i α.1, ∀ w ∈ rootGroupPoints P.i (2 • α.1),
      θV g + θW w = 0 → θW w = 0)
    (hlie : ∀ t : ℝ≥0, 0 < t → ∀ X, X ∈ L.rootBlockLie x α t ↔
      ∃ g ∈ P.filtration x α.1 t, ∃ w ∈ P.filtration x (2 • α.1) t, θV g + θW w = X)
    (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r) :
    HasMoyPrasadQuotientIso
      (Subgroup.closure (P.apartment.filtrationBlock x (fun _ => (r : ℝ)) α.1))
      (Subgroup.closure (P.apartment.filtrationBlock x (fun _ => (s : ℝ)) α.1))
      (L.rootBlockLie x α r).toAddSubgroup (L.rootBlockLie x α s).toAddSubgroup := by
  have hblock : ∀ t : ℝ, ∀ g, g ∈ Subgroup.closure
      (P.apartment.filtrationBlock x (fun _ => t) α.1) ↔
      ∃ a ∈ P.filtration x α.1 t, ∃ b ∈ P.filtration x (2 • α.1) t, a * b = g := by
    intro t g
    have hcl : Subgroup.closure (P.apartment.filtrationBlock x (fun _ => t) α.1) =
        P.filtrationBlockSubgroup hP x t α.2 := by
      rw [← Subgroup.closure_eq (P.filtrationBlockSubgroup hP x t α.2),
        coe_filtrationBlockSubgroup]
    rw [hcl, ← SetLike.mem_coe, coe_filtrationBlockSubgroup,
      KPApartmentData.mem_filtrationBlock,
      P.apartment.doubleFiltration_of_mem x α.1 t h2a]
  refine hasMoyPrasadQuotientIso_of_centralProduct
    (U := rootGroupPoints P.i α.1) (W := rootGroupPoints P.i (2 • α.1))
    (A₁ := P.filtration x α.1 r) (A₂ := P.filtration x α.1 s)
    (B₁ := P.filtration x (2 • α.1) r) (B₂ := P.filtration x (2 • α.1) s)
    θV θW (P.filtration_le_rootGroup x α.1 r)
    (P.apartment.filtration_antitone x α.1 (NNReal.coe_le_coe.2 hrs))
    (P.filtration_le_rootGroup x _ r)
    (P.apartment.filtration_antitone x _ (NNReal.coe_le_coe.2 hrs))
    (fun w hw u hu => P.doubleRootGroupPoints_commute hP α.2 hw hu) ?_ hV hVker hW hWinj hdisj
    (hblock r) (hblock s) (fun X => (hlie r hr X)) (fun X => (hlie s (hr.trans_le hrs) X))
  intro g hg hgW
  have h2r := (P.mem_filtration_two_nsmul_iff x α.2 h2a r hgW).1 hg
  refine P.apartment.filtration_antitone x _ ?_ h2r
  have : (s : ℝ) ≤ 2 * r := by exact_mod_cast hs
  exact this

end ParahoricBuildingData

end Langlands.Geometry.Building
