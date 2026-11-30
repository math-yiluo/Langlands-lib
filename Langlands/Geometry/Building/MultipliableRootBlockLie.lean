import Langlands.Geometry.Building.MultipliableRootQuotientJumps
import Langlands.Geometry.Building.RootModelUnramifiedLattice

/-! # The root-block lattices of a multipliable root

Let `a` be a relative root of `P` with `2a` a relative root. This module describes the lattice
`u_{a,x,t} + u_{2a,x,t}` (`rootBlockLie`) of `P.lieFiltrationData hZ hU hOrder hP` at depth
`t > 0` as `θV(U_{a,x,t}) + θW(U_{2a,x,t})`, where `θV` is a point-to-Lie map of the quotient
`U_a / U_{2a}` (`IsQuotientPointLie`, for instance `rootQuotientPointLie`) and
`θW = doubleRootPointLie`. The description (`mem_rootBlockLie_iff`) assumes, besides the
premises of the `LieFiltrationData` and the apartment axioms, the description of the Lie
lattices of the root models `𝒰_ψ` for the affine roots `ψ` with derivative `a` in terms of
`θV` (`MultipliableRootModelLieImage`), and the description of the depth-zero fixer in the
relative root groups over `K = F^ur` (`UnramifiedRootFiberOneStabilizerStatement`). The latter
gives the Lie lattices of the root models of the affine roots with derivative `2a` through
`rootModelLieImage_of_oneStabilizer`. Combined with
`multipliableRootBlock_hasMoyPrasadQuotientIso` this proves
`MultipliableRootBlockIsomorphismStatement` from `UnramifiedRootFiberOneStabilizerStatement` and
`MultipliableRootModelLieImageStatement` (`multipliableRootBlockIsomorphism_of_rootModelLie`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

/-- **Point-to-Lie maps of the quotient `U_a / U_{2a}`.** The properties of a map
`θV : G(F) → Lie(G)` used for the multipliable root blocks: it is additive on `U_a(F)`, its
kernel there is `U_{2a}(F)`, and a sum `θV(g) + θW(w)` with `g ∈ U_a(F)`, `w ∈ U_{2a}(F)`
vanishes only if `θW(w)` vanishes, for `θW = doubleRootPointLie`. -/
structure IsQuotientPointLie (hP : P.SatisfiesApartmentAxioms) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∈ relativeRoots P.i) (θV : rationalPoints G → GenericLie 𝒪[F] G) : Prop where
  map_mul : ∀ {g h : rationalPoints G}, g ∈ rootGroupPoints P.i α.1 →
    h ∈ rootGroupPoints P.i α.1 → θV (g * h) = θV g + θV h
  eq_zero_iff : ∀ {g : rationalPoints G}, g ∈ rootGroupPoints P.i α.1 →
    (θV g = 0 ↔ g ∈ rootGroupPoints P.i (2 • α.1))
  disjoint : ∀ {g w : rationalPoints G}, g ∈ rootGroupPoints P.i α.1 →
    w ∈ rootGroupPoints P.i (2 • α.1) → θV g + P.doubleRootPointLie hP α h2a w = 0 →
      P.doubleRootPointLie hP α h2a w = 0

theorem IsQuotientPointLie.map_one {hP : P.SatisfiesApartmentAxioms} {α : relativeRoots P.i}
    {h2a : 2 • α.1 ∈ relativeRoots P.i} {θV : rationalPoints G → GenericLie 𝒪[F] G}
    (hθ : P.IsQuotientPointLie hP α h2a θV) : θV 1 = 0 := by
  have h := hθ.map_mul (rootGroupPoints P.i α.1).one_mem (rootGroupPoints P.i α.1).one_mem
  rw [mul_one] at h
  exact left_eq_add.mp h

/-- The Lie lattice of the root model `𝒰_ψ` of every affine root `ψ` with derivative the
multipliable root `a` is `θV(U_ψ) + θW(U_ψ ∩ U_{2a}(F))` (KP §C.4 and §C.5.4), for a given
point-to-Lie map `θV` of the quotient and `θW = doubleRootPointLie`. -/
def MultipliableRootModelLieImage (hU : AffineRootGroupModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∈ relativeRoots P.i) (θV : rationalPoints G → GenericLie 𝒪[F] G) : Prop :=
  ∀ ψ : P.affineRoots, ψ.1.linear = rootForm P.i α → ∀ X : GenericLie 𝒪[F] G,
    X ∈ P.affineRootModelLie hU hP ψ ↔
      ∃ g ∈ P.affineRootGroup α ψ.1, ∃ w ∈ P.affineRootGroup α ψ.1,
        w ∈ rootGroupPoints P.i (2 • α.1) ∧
          θV g + P.doubleRootPointLie hP α h2a w = X

theorem doubleRootPointLie_one (hP : P.SatisfiesApartmentAxioms) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∈ relativeRoots P.i) : P.doubleRootPointLie hP α h2a 1 = 0 := by
  have h := P.rootPointLie_mul (P.doubleRelativeRoot α h2a)
    (P.hasNoHigherRoots_doubleRelativeRoot hP α h2a) (rootGroupPoints P.i (2 • α.1)).one_mem
    (rootGroupPoints P.i (2 • α.1)).one_mem
  rw [mul_one] at h
  exact left_eq_add.mp h

theorem doubleRootPointLie_mul (hP : P.SatisfiesApartmentAxioms) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∈ relativeRoots P.i) {g h : rationalPoints G}
    (hg : g ∈ rootGroupPoints P.i (2 • α.1)) (hh : h ∈ rootGroupPoints P.i (2 • α.1)) :
    P.doubleRootPointLie hP α h2a (g * h) =
      P.doubleRootPointLie hP α h2a g + P.doubleRootPointLie hP α h2a h :=
  P.rootPointLie_mul (P.doubleRelativeRoot α h2a)
    (P.hasNoHigherRoots_doubleRelativeRoot hP α h2a) hg hh

theorem eq_one_of_doubleRootPointLie_eq_zero (hP : P.SatisfiesApartmentAxioms)
    (α : relativeRoots P.i) (h2a : 2 • α.1 ∈ relativeRoots P.i) {g : rationalPoints G}
    (hg : g ∈ rootGroupPoints P.i (2 • α.1)) (h0 : P.doubleRootPointLie hP α h2a g = 0) :
    g = 1 :=
  P.rootPointLie_injOn (P.doubleRelativeRoot α h2a)
    (P.hasNoHigherRoots_doubleRelativeRoot hP α h2a) hg (rootGroupPoints P.i (2 • α.1)).one_mem
    (h0.trans (P.doubleRootPointLie_one hP α h2a).symm)

theorem rootQuotientPointLie_one (hP : P.SatisfiesApartmentAxioms) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∈ relativeRoots P.i) : P.rootQuotientPointLie hP α h2a 1 = 0 :=
  (P.rootQuotientPointLie_eq_zero_iff hP α h2a (rootGroupPoints P.i α.1).one_mem).2
    (rootGroupPoints P.i (2 • α.1)).one_mem

/-- The point-to-Lie map `rootQuotientPointLie` of the quotient has the properties
recorded in `IsQuotientPointLie`. -/
theorem isQuotientPointLie_rootQuotientPointLie (hP : P.SatisfiesApartmentAxioms)
    (α : relativeRoots P.i) (h2a : 2 • α.1 ∈ relativeRoots P.i) :
    P.IsQuotientPointLie hP α h2a (P.rootQuotientPointLie hP α h2a) where
  map_mul hg hh := P.rootQuotientPointLie_mul hP α h2a hg hh
  eq_zero_iff hg := P.rootQuotientPointLie_eq_zero_iff hP α h2a hg
  disjoint _ _ h := P.doubleRootPointLie_eq_zero_of_add_eq_zero hP α h2a h

/-- **The root-block lattice of a multipliable root.** Under
`MultipliableRootModelLieImage` and `UnramifiedRootFiberOneStabilizerStatement`, for `t > 0`
the lattice `u_{a,x,t} + u_{2a,x,t}` of the constructed `LieFiltrationData` consists of the
sums `θV(g) + θW(w)` with `g ∈ U_{a,x,t}` and `w ∈ U_{2a,x,t}`. -/
theorem mem_rootBlockLie_iff (hfix : UnramifiedRootFiberOneStabilizerStatement.{u})
    (hZ : CentralizerModelStatement.{u}) (hU : AffineRootGroupModelStatement.{u})
    (hOrder : MinimalCongruentOrderStatement.{u}) (hP : P.SatisfiesApartmentAxioms)
    (x : P.Apartment) (α : relativeRoots P.i) (h2a : 2 • α.1 ∈ relativeRoots P.i)
    (θV : rationalPoints G → GenericLie 𝒪[F] G) (hθ : P.IsQuotientPointLie hP α h2a θV)
    (hmult : P.MultipliableRootModelLieImage hU hP α h2a θV) (t : ℝ≥0) (ht : 0 < t)
    (X : GenericLie 𝒪[F] G) :
    X ∈ (P.lieFiltrationData hZ hU hOrder hP).rootBlockLie x α t ↔
      ∃ g ∈ P.filtration x α.1 t, ∃ w ∈ P.filtration x (2 • α.1) t,
        θV g + P.doubleRootPointLie hP α h2a w = X := by
  set L := P.lieFiltrationData hZ hU hOrder hP
  set β := P.doubleRelativeRoot α h2a
  have hβhigh := P.hasNoHigherRoots_doubleRelativeRoot hP α h2a
  have hWU := P.rootGroupPoints_two_nsmul_le α.1
  have htR : (0 : ℝ) ≤ t := t.2
  -- the target as an additive subgroup
  let T : AddSubgroup (GenericLie 𝒪[F] G) :=
    { carrier := {X | ∃ g ∈ P.filtration x α.1 t, ∃ w ∈ P.filtration x (2 • α.1) t,
        θV g + P.doubleRootPointLie hP α h2a w = X}
      zero_mem' := ⟨1, (P.filtration x α.1 t).one_mem, 1, (P.filtration x _ t).one_mem, by
        simp only [hθ.map_one, P.doubleRootPointLie_one, add_zero]⟩
      add_mem' := by
        rintro _ _ ⟨g, hg, w, hw, rfl⟩ ⟨g', hg', w', hw', rfl⟩
        refine ⟨g * g', (P.filtration x α.1 t).mul_mem hg hg', w * w',
          (P.filtration x _ t).mul_mem hw hw', ?_⟩
        rw [hθ.map_mul (P.filtration_le_rootGroup x _ t hg)
            (P.filtration_le_rootGroup x _ t hg'),
          P.doubleRootPointLie_mul hP α h2a (P.filtration_le_rootGroup x _ t hw)
            (P.filtration_le_rootGroup x _ t hw')]
        abel
      neg_mem' := by
        rintro _ ⟨g, hg, w, hw, rfl⟩
        refine ⟨g⁻¹, (P.filtration x α.1 t).inv_mem hg, w⁻¹, (P.filtration x _ t).inv_mem hw, ?_⟩
        have hgU := P.filtration_le_rootGroup x _ t hg
        have hwU := P.filtration_le_rootGroup x _ t hw
        have h1 := hθ.map_mul ((rootGroupPoints P.i α.1).inv_mem hgU) hgU
        have h2 := P.doubleRootPointLie_mul hP α h2a
          ((rootGroupPoints P.i (2 • α.1)).inv_mem hwU) hwU
        rw [inv_mul_cancel, hθ.map_one] at h1
        rw [inv_mul_cancel, P.doubleRootPointLie_one] at h2
        change θV g⁻¹ + P.doubleRootPointLie hP α h2a w⁻¹ =
          -(θV g + P.doubleRootPointLie hP α h2a w)
        rw [eq_neg_of_add_eq_zero_left h1.symm, eq_neg_of_add_eq_zero_left h2.symm]
        abel }
  -- the root models of `2a`
  have hdouble : ∀ ψ : P.affineRoots, ψ.1.linear = rootForm P.i β →
      (P.affineRootModelLie hU hP ψ : Set (GenericLie 𝒪[F] G)) =
        P.doubleRootPointLie hP α h2a '' (P.affineRootGroup β ψ.1) := by
    intro ψ hψ
    obtain hder := P.eq_affineRootDerivative ψ hψ
    have hhigh' : RelativeRoot.HasNoHigherRoots P.i (P.affineRootDerivative ψ).1 := by
      rw [← hder]
      exact hβhigh
    rw [P.affineRootModelLie_eq_image hU hP ψ hhigh'
      (P.rootModelLieImage_of_oneStabilizer hU hP hfix ψ hhigh')]
    have key : ∀ (ρ : relativeRoots P.i) (h1 : RelativeRoot.HasNoHigherRoots P.i ρ.1)
        (h2 : RelativeRoot.HasNoHigherRoots P.i β.1), β = ρ →
        P.rootPointLie ρ h1 = P.rootPointLie β h2 := by
      rintro ρ h1 h2 rfl
      rfl
    rw [key _ hhigh' hβhigh hder, ← hder]
    rfl
  constructor
  · -- `rootBlockLie ⊆ T`
    intro hX
    change X ∈ L.rootLie x α t ⊔ ⨆ (β' : relativeRoots P.i) (_ : β'.1 = 2 • α.1),
      L.rootLie x β' t at hX
    obtain ⟨Y, hY, Z, hZ', rfl⟩ := Submodule.mem_sup.1 hX
    refine T.add_mem ?_ ?_
    · refine Submodule.iSup_induction _ (motive := fun X => X ∈ T) hY
        (fun ψ Y' hY' => ?_) T.zero_mem (fun _ _ => T.add_mem)
      refine Submodule.iSup_induction _ (motive := fun X => X ∈ T) hY'
        (fun hψ Z' hZ'' => ?_) T.zero_mem (fun _ _ => T.add_mem)
      refine Submodule.iSup_induction _ (motive := fun X => X ∈ T) hZ''
        (fun hψt W' hW' => ?_) T.zero_mem (fun _ _ => T.add_mem)
      obtain ⟨g, hg, w, hw, hwW, rfl⟩ := (hmult ψ hψ W').1 hW'
      change g ∈ P.apartment.affineRootGroup α ψ.1 at hg
      change w ∈ P.apartment.affineRootGroup α ψ.1 at hw
      rw [KPApartmentData.affineRootGroup_eq_filtration hψ x] at hg hw
      refine ⟨g, P.apartment.filtration_antitone x _ hψt hg, w, ?_, rfl⟩
      have h2 := (P.mem_filtration_two_nsmul_iff x α.2 h2a _ hwW).1 hw
      refine P.apartment.filtration_antitone x _ ?_ h2
      linarith
    · refine Submodule.iSup_induction _ (motive := fun X => X ∈ T) hZ'
        (fun β' Y' hY' => ?_) T.zero_mem (fun _ _ => T.add_mem)
      refine Submodule.iSup_induction _ (motive := fun X => X ∈ T) hY'
        (fun hβ' Z' hZ'' => ?_) T.zero_mem (fun _ _ => T.add_mem)
      obtain rfl : β' = β := Subtype.ext hβ'
      refine Submodule.iSup_induction _ (motive := fun X => X ∈ T) hZ''
        (fun ψ Y'' hY'' => ?_) T.zero_mem (fun _ _ => T.add_mem)
      refine Submodule.iSup_induction _ (motive := fun X => X ∈ T) hY''
        (fun hψ Z'' hZ''' => ?_) T.zero_mem (fun _ _ => T.add_mem)
      refine Submodule.iSup_induction _ (motive := fun X => X ∈ T) hZ'''
        (fun hψt W' hW' => ?_) T.zero_mem (fun _ _ => T.add_mem)
      have hW'' : W' ∈ (P.affineRootModelLie hU hP ψ : Set (GenericLie 𝒪[F] G)) := hW'
      rw [hdouble ψ hψ] at hW''
      obtain ⟨w, hw, rfl⟩ := hW''
      change w ∈ P.apartment.affineRootGroup β ψ.1 at hw
      rw [KPApartmentData.affineRootGroup_eq_filtration hψ x] at hw
      refine ⟨1, (P.filtration x α.1 t).one_mem, w, P.apartment.filtration_antitone x _ hψt hw, ?_⟩
      simp only [hθ.map_one, zero_add]
  · -- `T ⊆ rootBlockLie`
    rintro ⟨g, hg, w, hw, rfl⟩
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · by_cases hgW : g ∈ rootGroupPoints P.i (2 • α.1)
      · rw [show θV g = 0 from (hθ.eq_zero_iff (P.filtration_le_rootGroup x _ t hg)).2 hgW]
        exact Submodule.zero_mem _
      obtain ⟨ψ, hψ, hψt, w₀, hw₀, hgw⟩ := P.exists_affineRoot_mul_mem hP x α h2a hg hgW
      have hθg : θV g = θV (g * w₀) + P.doubleRootPointLie hP α h2a 1 := by
        rw [hθ.map_mul (P.filtration_le_rootGroup x _ t hg) (hWU hw₀),
          (hθ.eq_zero_iff (hWU hw₀)).2 hw₀, P.doubleRootPointLie_one]
        simp
      rw [hθg]
      refine L.affineRootLie_le_rootLie ψ hψ hψt ((hmult ψ hψ _).2 ⟨g * w₀, hgw, 1,
        (P.affineRootGroup α ψ.1).one_mem, (rootGroupPoints P.i (2 • α.1)).one_mem, rfl⟩)
    · by_cases hw1 : w = 1
      · rw [hw1, show P.doubleRootPointLie hP α h2a 1 = 0 from P.doubleRootPointLie_one hP α h2a]
        exact Submodule.zero_mem _
      have h4 : 2 • β.1 ∉ relativeRoots P.i := by
        have : 2 • β.1 = 4 • α.1 := by
          simp only [β, doubleRelativeRoot, smul_smul]
          norm_num
        rw [this]
        exact P.nsmul_not_mem_relativeRoots_of_three_le hP α (by norm_num)
      obtain ⟨ψ, hψ, hψt, hwψ⟩ := P.exists_affineRoot_of_mem_filtration x β h4 hw hw1
      have hmem : P.doubleRootPointLie hP α h2a w ∈ P.affineRootModelLie hU hP ψ := by
        have : P.doubleRootPointLie hP α h2a w ∈ P.doubleRootPointLie hP α h2a '' (P.affineRootGroup β ψ.1) := ⟨w, hwψ, rfl⟩
        rw [← hdouble ψ hψ] at this
        exact this
      refine Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem rfl ?_)
      exact L.affineRootLie_le_rootLie ψ hψ hψt hmem

end ParahoricBuildingData

/-- **The Lie lattices of the root models of multipliable roots** (KP §C.4 and §C.5.4): for
every multipliable relative root `a` there is a point-to-Lie map `θV` of the quotient
`U_a / U_{2a}` such that, for every affine root `ψ` with derivative `a`, the Lie lattice of the
chosen root model `𝒰_ψ` is `θV(U_ψ) + θW(U_ψ ∩ U_{2a}(F))`. -/
def MultipliableRootModelLieImageStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hU : AffineRootGroupModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∈ relativeRoots P.i),
    ∃ θV : rationalPoints G → GenericLie 𝒪[F] G,
      P.IsQuotientPointLie hP α h2a θV ∧ P.MultipliableRootModelLieImage hU hP α h2a θV

/-- **The multipliable root-block isomorphism from the Lie lattices of the root models.** -/
theorem multipliableRootBlockIsomorphism_of_rootModelLie
    (hfix : UnramifiedRootFiberOneStabilizerStatement.{u})
    (hmult : MultipliableRootModelLieImageStatement.{u}) :
    MultipliableRootBlockIsomorphismStatement.{u} := by
  intro F _ _ _ _ G _ P hZ hU hOrder hP x α _ h2a r s hr hrs hs
  obtain ⟨θV, hθ, hm⟩ := hmult F G P hU hP α h2a
  refine P.multipliableRootBlock_hasMoyPrasadQuotientIso hP _ x α h2a
    θV (P.doubleRootPointLie hP α h2a)
    (fun g hg h hh => hθ.map_mul hg hh)
    (fun g hg => hθ.eq_zero_iff hg)
    (fun g hg h hh => P.doubleRootPointLie_mul hP α h2a hg hh)
    (fun g hg h0 => P.eq_one_of_doubleRootPointLie_eq_zero hP α h2a hg h0)
    (fun g hg w hw h => hθ.disjoint hg hw h)
    (fun t ht X => P.mem_rootBlockLie_iff hfix hZ hU hOrder hP x α h2a θV hθ hm t ht X)
    r s hr hrs hs

end Langlands.Geometry.Building
