import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadIsomorphism

/-! # Root-block quotient isomorphisms from Lie coordinates -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel Pointwise CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

/-- A quasi-additive coordinate `θ : Γ → M` on `H₁` whose additivity defect lies in `g₂`, which
maps `H₁` onto `g₁` and detects `H₂` on `H₁`, induces `HasMoyPrasadQuotientIso H₁ H₂ g₁ g₂`,
that is, `H₁ / (H₁ ∩ H₂) ≅ g₁ / (g₁ ∩ g₂)` via `g ↦ θ g`. The subgroups need not be nested;
when `H₂ ≤ H₁` and `g₂ ≤ g₁` this is `H₁ / H₂ ≅ g₁ / g₂`. -/
theorem hasMoyPrasadQuotientIso_of_coordinate {Γ M : Type*} [Group Γ] [AddCommGroup M]
    {H₁ H₂ : Subgroup Γ} {g₁ g₂ : AddSubgroup M} (θ : Γ → M)
    (hmem : ∀ g ∈ H₁, θ g ∈ g₁)
    (hsurj : ∀ X ∈ g₁, ∃ g ∈ H₁, θ g = X)
    (hmul : ∀ g ∈ H₁, ∀ h ∈ H₁, θ (g * h) - θ g - θ h ∈ g₂)
    (hker : ∀ g ∈ H₁, (θ g ∈ g₂ ↔ g ∈ H₂)) :
    HasMoyPrasadQuotientIso H₁ H₂ g₁ g₂ := by
  let q : H₁ → g₁ ⧸ g₂.addSubgroupOf g₁ := fun g =>
    QuotientAddGroup.mk ⟨θ g, hmem g g.2⟩
  have hq_zero : ∀ g : H₁, q g = 0 ↔ θ g ∈ g₂ := by
    intro g
    simp only [q, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  have hq_mul : ∀ g h : H₁, q (g * h) = q g + q h := by
    intro g h
    simp only [q]
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    have := g₂.neg_mem (hmul g g.2 h h.2)
    convert this using 1
    simp only [AddSubgroup.coe_neg, AddSubgroup.coe_add, Subgroup.coe_mul]
    abel
  have hq_one : q 1 = 0 := by
    have h1 := hq_mul 1 1
    rw [mul_one] at h1
    have : q 1 + q 1 = q 1 + 0 := by rw [← h1, add_zero]
    exact add_left_cancel this
  refine ⟨{ toFun := fun g => Multiplicative.ofAdd (q g)
            map_one' := by simp only [hq_one, ofAdd_zero]
            map_mul' := fun g h => by simp only [hq_mul, ofAdd_add] }, ?_, ?_⟩
  · intro z
    obtain ⟨⟨X, hX⟩, hz⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd z)
    obtain ⟨g, hg, rfl⟩ := hsurj X hX
    refine ⟨⟨g, hg⟩, ?_⟩
    change Multiplicative.ofAdd (q ⟨g, hg⟩) = z
    rw [← ofAdd_toAdd z, ← hz]
  · ext g
    simp only [MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.mem_subgroupOf]
    rw [ofAdd_eq_one, hq_zero]
    exact hker g g.2

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

/-! ### Root blocks of roots whose double is not a root -/

/-- If `2a` is not a relative root, the block `U_{a,x,t} U_{2a,x,t}` generates `U_{a,x,t}`. -/
theorem closure_filtrationBlock_of_double_not_mem (x : P.Apartment) (t : ℝ)
    {a : characterLattice P.S} (h2a : 2 • a ∉ relativeRoots P.i) :
    Subgroup.closure (P.apartment.filtrationBlock x (fun _ => t) a) = P.filtration x a t := by
  have hset : P.apartment.filtrationBlock x (fun _ => t) a =
      (P.filtration x a t : Set (rationalPoints G)) := by
    rw [KPApartmentData.filtrationBlock, P.apartment.doubleFiltration_of_not_mem x a t h2a,
      Subgroup.coe_bot, Set.mul_singleton]
    simp only [mul_one, Set.image_id']
  rw [hset, Subgroup.closure_eq]

/-- If `2a` is not a relative root, every nontrivial element of `U_{a,x,t}` lies in `U_ψ` for an
affine root `ψ` with derivative `a` and `ψ(x) ≥ t`: the affine function with value `x_a(u)`
at `x` is an affine root, since `u ∉ U_{ψ+}` and `U_{2a}(F)` is trivial. -/
theorem exists_affineRoot_of_mem_filtration (x : P.Apartment) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∉ relativeRoots P.i) {t : ℝ} {g : rationalPoints G}
    (hg : g ∈ P.filtration x α t) (hg1 : g ≠ 1) :
    ∃ ψ : P.affineRoots, ψ.1.linear = rootForm P.i α ∧ t ≤ ψ.1 x ∧
      g ∈ P.affineRootGroup α ψ.1 := by
  obtain ⟨hgU, hgt⟩ := KPApartmentData.mem_filtration.1 hg
  have hne : x.val α g ≠ ⊤ := fun h =>
    hg1 ((x.isValuation.eq_top_iff α α.2 g hgU).1 h)
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 hne
  let ψ := P.apartment.affineFunctional α x v
  have hψlin : ψ.linear = rootForm P.i α := rfl
  have hψx : ψ x = v := by
    simp only [ψ, KPApartmentData.affineFunctional_apply, vsub_self, map_zero, zero_add]
  have hgψ : g ∈ P.affineRootGroup α ψ := by
    rw [KPApartmentData.mem_affineRootGroup_iff hψlin x, hψx]
    exact ⟨hgU, hv.le⟩
  have hgψ' : g ∉ P.apartment.affineRootGroupPlus α ψ := by
    rw [KPApartmentData.mem_affineRootGroupPlus_iff hψlin x, hψx, ← hv]
    exact fun h => lt_irrefl _ h.2
  have hψ : ψ ∈ P.affineRoots := by
    refine ⟨α, hψlin, fun hsub => hgψ' ?_⟩
    obtain ⟨u, hu, w, hw, huw⟩ := hsub hgψ
    have hdouble : doubleRootGroupPoints P.i α.1 = ⊥ := by
      classical
      simp only [doubleRootGroupPoints, ite_eq_right_iff]
      exact fun h => absurd h h2a
    rw [hdouble] at hw
    change u * w = g at huw
    rw [Subgroup.mem_bot.1 hw, mul_one] at huw
    rw [← huw]
    exact hu
  refine ⟨⟨ψ, hψ⟩, hψlin, ?_, hgψ⟩
  rw [hψx]
  rw [← hv] at hgt
  exact WithTop.coe_le_coe.1 hgt

namespace LieFiltrationData

variable {P} (L : P.LieFiltrationData)

/-- If `2a` is not a relative root, the Lie block is `u_{a,x,t}`. -/
theorem rootBlockLie_of_double_not_mem (x : P.Apartment) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∉ relativeRoots P.i) (t : NNReal) :
    L.rootBlockLie x α t = L.rootLie x α t := by
  rw [rootBlockLie]
  have : (⨆ (β : relativeRoots P.i) (_ : β.1 = 2 • α.1), L.rootLie x β t) = ⊥ := by
    refine iSup_eq_bot.2 fun β => iSup_eq_bot.2 fun hβ => ?_
    exact absurd (hβ ▸ β.2) h2a
  rw [this, sup_bot_eq]

end LieFiltrationData

/-- **Root blocks from additive Lie coordinates.** Let `a` be a relative root with `2a` not a
root, and let `θ : G(F) → Lie(G)` be additive and injective on `U_a(F)` and carry every affine
root group `U_ψ` (`ψ` with derivative `a`) onto the supplied lattice `u_ψ`. Then
`HasMoyPrasadQuotientIso` holds for the root blocks of `P` and of `L` at any depths `r, s`; for
`r ≤ s` this is `U_{a,x,r} / U_{a,x,s} ≅ u_{a,x,r} / u_{a,x,s}`. (For `r > s` the denominators
are larger than the numerators, and the proposition, which intersects each denominator with its
numerator, compares two trivial quotients.) -/
theorem rootBlock_hasMoyPrasadQuotientIso_of_additiveCoordinate (L : P.LieFiltrationData)
    (x : P.Apartment) (α : relativeRoots P.i) (h2a : 2 • α.1 ∉ relativeRoots P.i)
    (θ : rationalPoints G → GenericLie 𝒪[F] G)
    (hadd : ∀ g ∈ rootGroupPoints P.i α.1, ∀ h ∈ rootGroupPoints P.i α.1,
      θ (g * h) = θ g + θ h)
    (hinj : Set.InjOn θ (rootGroupPoints P.i α.1))
    (hlie : ∀ ψ : P.affineRoots, ψ.1.linear = rootForm P.i α →
      (L.affineRootLie ψ : Set (GenericLie 𝒪[F] G)) = θ '' (P.affineRootGroup α ψ.1))
    (r s : NNReal) :
    HasMoyPrasadQuotientIso
      (Subgroup.closure (P.apartment.filtrationBlock x (fun _ => (r : ℝ)) α.1))
      (Subgroup.closure (P.apartment.filtrationBlock x (fun _ => (s : ℝ)) α.1))
      (L.rootBlockLie x α r).toAddSubgroup (L.rootBlockLie x α s).toAddSubgroup := by
  have hθ1 : θ 1 = 0 := by
    have h := hadd 1 (rootGroupPoints P.i α.1).one_mem 1 (rootGroupPoints P.i α.1).one_mem
    rw [mul_one] at h
    have : θ 1 + θ 1 = θ 1 + 0 := by rw [← h, add_zero]
    exact add_left_cancel this
  -- the image of `U_{a,x,t}` under `θ` is an additive subgroup
  let image : ℝ → AddSubgroup (GenericLie 𝒪[F] G) := fun t =>
    { carrier := θ '' (P.filtration x α t)
      zero_mem' := ⟨1, (P.filtration x α t).one_mem, hθ1⟩
      add_mem' := by
        rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
        exact ⟨g * h, (P.filtration x α t).mul_mem hg hh,
          hadd g (P.filtration_le_rootGroup x α t hg) h (P.filtration_le_rootGroup x α t hh)⟩
      neg_mem' := by
        rintro _ ⟨g, hg, rfl⟩
        refine ⟨g⁻¹, (P.filtration x α t).inv_mem hg, ?_⟩
        have hgU := P.filtration_le_rootGroup x α t hg
        have h := hadd g⁻¹ ((rootGroupPoints P.i α.1).inv_mem hgU) g hgU
        rw [inv_mul_cancel, hθ1] at h
        exact eq_neg_of_add_eq_zero_left h.symm }
  -- `u_{a,x,t}` is the image of `U_{a,x,t}`
  have hroot : ∀ t : NNReal, (L.rootLie x α t).toAddSubgroup = image t := by
    intro t
    apply le_antisymm
    · intro X hX
      change X ∈ ⨆ (ψ : P.affineRoots) (_ : ψ.1.linear = rootForm P.i α)
        (_ : ((t : NNReal) : ℝ) ≤ ψ.1 x), L.affineRootLie ψ at hX
      refine Submodule.iSup_induction _ (motive := fun X => X ∈ image t) hX
        (fun ψ Y hY => ?_) (image t).zero_mem (fun _ _ => (image t).add_mem)
      refine Submodule.iSup_induction _ (motive := fun X => X ∈ image t) hY
        (fun hψ Z hZ => ?_) (image t).zero_mem (fun _ _ => (image t).add_mem)
      refine Submodule.iSup_induction _ (motive := fun X => X ∈ image t) hZ
        (fun ht W hW => ?_) (image t).zero_mem (fun _ _ => (image t).add_mem)
      have hW' : W ∈ (L.affineRootLie ψ : Set (GenericLie 𝒪[F] G)) := hW
      rw [hlie ψ hψ] at hW'
      obtain ⟨g, hg, rfl⟩ := hW'
      refine ⟨g, ?_, rfl⟩
      have hg' : g ∈ P.apartment.affineRootGroup α ψ.1 := hg
      rw [KPApartmentData.affineRootGroup_eq_filtration hψ x] at hg'
      exact P.apartment.filtration_antitone x α ht hg'
    · rintro _ ⟨g, hg, rfl⟩
      by_cases hg1 : g = 1
      · rw [hg1, hθ1]
        exact (L.rootLie x α t).zero_mem
      obtain ⟨ψ, hψ, ht, hgψ⟩ := P.exists_affineRoot_of_mem_filtration x α h2a hg hg1
      have hmem : θ g ∈ (L.affineRootLie ψ : Set (GenericLie 𝒪[F] G)) := by
        rw [hlie ψ hψ]
        exact ⟨g, hgψ, rfl⟩
      exact L.affineRootLie_le_rootLie ψ hψ ht hmem
  have hblock : ∀ t : NNReal,
      (L.rootBlockLie x α t).toAddSubgroup = image t := by
    intro t
    rw [L.rootBlockLie_of_double_not_mem x α h2a t, hroot t]
  rw [P.closure_filtrationBlock_of_double_not_mem x r h2a,
    P.closure_filtrationBlock_of_double_not_mem x s h2a, hblock r, hblock s]
  refine hasMoyPrasadQuotientIso_of_coordinate θ (fun g hg => ⟨g, hg, rfl⟩)
    (fun X ⟨g, hg, hX⟩ => ⟨g, hg, hX⟩) (fun g hg h hh => ?_) (fun g hg => ?_)
  · rw [hadd g (P.filtration_le_rootGroup x α r hg) h (P.filtration_le_rootGroup x α r hh)]
    simp only [add_sub_cancel_left, sub_self]
    exact (image s).zero_mem
  · constructor
    · rintro ⟨h, hh, hθ⟩
      have := hinj (P.filtration_le_rootGroup x α s hh) (P.filtration_le_rootGroup x α r hg) hθ
      rw [← this]
      exact hh
    · intro hg'
      exact ⟨g, hg', rfl⟩

end ParahoricBuildingData

end Langlands.Geometry.Building
