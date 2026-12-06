import Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestriction
import Langlands.Covering.BrylinskiDeligne.TypeARankOneMatsumotoKernelProof
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverCorootCocycleProof
import Langlands.Covering.BrylinskiDeligne.PinnedRankOneSteinbergProof

/-! # Proof that a cover by `K₂` restricts to Kubota's cover on the `SL₂` of a root

This module proves `RootKubotaRestrictionStatement` (theorem `rootKubotaRestriction`).

Let `S : SteinbergTorusCover q M δ E` be a central extension of `G(k)` by `K₂(k)` and `α` a root
of the simply connected cover `C` of the derived group, with opposite root `−α`. Write
`κ = rootKubotaSymbol Q α`, `K = KubotaCover κ`, `St₁` for the Steinberg group of `SL₂`
(`TypeASteinbergGroup 1 k`, generators `x₊(t)` at the upper root `(0, 1)` and `x₋(t)` at the
lower root `(1, 0)`) and `L = kubotaSteinbergLift κ : St₁ →* K`.

* `rootPairFamily S α` is the family `x₊(t) ↦ x̃_α(t)`, `x₋(t) ↦ x̃_{−α}(t)` in `E`. It satisfies
  the relations of `St₁` (`rootPairFamily_satisfiesSteinbergRelations`). Additivity comes from
  `rootLift_add`. The rank-one relation `w(a) x(u) w(−a) = x'(−a⁻² u)` follows from
  `conj_weylLift_rootLift` at `α` and at `−α`, using `weylLift_neg` for the inverse
  Weyl lift. The Weyl words of the family are the lifts `ñ_{±α}(a)` (`weylLift_eq`).
* The induced homomorphism `rootPairHom S α : St₁ →* E` lies over `rootSL2Hom q M α`
  (`rightHom_comp_rootPairHom`), and it sends the torus defect `h(a) h(b) h(ab)⁻¹` at the upper
  root to `s_α(a) s_α(b) s_α(ab)⁻¹`, hence to `{a, b}^{Q(α^∨)}` when the coroot sections satisfy
  Steinberg's cocycle formula at `α` (`rootPairHom_torusDefect`).
* `symplecticSteinbergK2_hom_ext` determines homomorphisms from the symplectic symbol group to
  any group by their values on the symbols, which generate it (`closure_range_symbol`).
* On the kernel `N` of `St₁ → SL(2, k)` the homomorphisms `L` and `rootPairHom S α` both send an
  element to the image of one class of `K₂(k)` (`exists_inl_of_mem_ker`). By Matsumoto's
  theorem (`typeARankOneMatsumotoKernel`) `N` is the image of the symplectic symbol group, and
  each symbol goes to a torus defect, which `L` and `rootPairHom S α` send to `{a, b}^{Q(α^∨)}`
  in `K` and in `E`.
* `kubotaPairHom κ : K₂(k) × St₁ →* K`, `(c, g) ↦ inl c · L(g)`, is onto, and the kernel of
  `kubotaPairHom κ` lies in the kernel of `coverPairHom S α`, `(c, g) ↦ S.inl c · rootPairHom S α g`
  (`ker_kubotaPairHom_le`). The induced homomorphism `rootKubotaHom S α hcoc : K →* E` has the
  four properties of `RootKubotaRestrictionStatement` (`exists_rootKubotaHom`).
* `rootKubotaRestriction_of_corootSectionCocycle` derives `RootKubotaRestrictionStatement`
  from `CorootSectionCocycleStatement`. The theorem `rootKubotaRestriction` supplies the
  cocycle formula via `corootSectionCocycleStatement_holds`.

## References

* J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by `K₂`*,
  Publ. Math. IHÉS 94 (2001), §11.1 with (11.1.4)–(11.1.5), printed pp. 72–73, and
  §11.2, printed pp. 74–75.
* T. Kubota, *Topological covering of `SL(2)` over a local field*, J. Math. Soc. Japan 19
  (1967), formula (2), printed p. 114.
* H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples déployés*,
  Ann. Sci. ENS (4) 2 (1969), §5, Théorème 5.10 and Corollaires 5.11–5.12, printed pp. 22–31.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory Langlands.KazhdanPatterson Langlands.NormalizedTwoCocycle.Extension
open scoped CategoryTheory.MonObj MatrixGroups

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly

set_option autoImplicit false

attribute [local instance] Langlands.trivialCoefficientAction

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

local notation "D₁" => typeASteinbergData 1
local notation "α₀" => TypeARoot.simple (m := 1) 0

namespace RootKubotaRestriction

/-! ### The homomorphism from the Steinberg group of `SL₂` -/

section RootPair

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)
  (α : q.pinning.rootIndex)

/-- The family `x₊(t) ↦ x̃_α(t)`, `x₋(t) ↦ x̃_{−α}(t)` on the two roots of `SL₂`. -/
def rootPairFamily (β : TypeARoot 2) (t : k) : E :=
  if β = α₀ then S.rootLift α t
  else S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite α) t

theorem rootPairFamily_upper (t : k) : rootPairFamily S α α₀ t = S.rootLift α t :=
  ite_eq_left_iff.mpr (fun h => (h rfl).elim)

theorem rootPairFamily_lower (t : k) :
    rootPairFamily S α (α₀).opposite t =
      S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite α) t :=
  ite_eq_right (by decide : (α₀).opposite ≠ α₀)

theorem weylWord_rootPairFamily_upper (a : kˣ) :
    (D₁).weylWord (rootPairFamily S α) α₀ a = S.weylLift α a := by
  rw [SteinbergTorusCover.weylLift_eq]
  change rootPairFamily S α α₀ a * rootPairFamily S α (α₀).opposite (-(a : k)⁻¹) *
      rootPairFamily S α α₀ a = _
  rw [rootPairFamily_upper, rootPairFamily_lower]

theorem weylWord_rootPairFamily_lower (a : kˣ) :
    (D₁).weylWord (rootPairFamily S α) (α₀).opposite a =
      S.weylLift ((chevalleySteinbergData CD .atLeastTwo).opposite α) a := by
  rw [SteinbergTorusCover.weylLift_eq,
    (chevalleySteinbergData CD .atLeastTwo).opposite_involutive α]
  change rootPairFamily S α (α₀).opposite a * rootPairFamily S α ((α₀).opposite).opposite
      (-(a : k)⁻¹) * rootPairFamily S α (α₀).opposite a = _
  have hα : ((α₀).opposite).opposite = α₀ := rfl
  rw [hα, rootPairFamily_upper, rootPairFamily_lower]

/-- The family `x±(t) ↦ x̃_{±α}(t)` satisfies the relations (A) and (B′) of the Steinberg group
of `SL₂`. -/
theorem rootPairFamily_satisfiesSteinbergRelations :
    (D₁).SatisfiesSteinbergRelations (rootPairFamily S α) := by
  constructor
  · intro β s t
    rcases TypeARankOne.root_eq_positive_or_opposite β with rfl | rfl
    · simp only [rootPairFamily_upper, SteinbergTorusCover.rootLift_add]
    · simp only [rootPairFamily_lower, SteinbergTorusCover.rootLift_add]
  · intro β a u
    rcases TypeARankOne.root_eq_positive_or_opposite β with rfl | rfl
    · change (D₁).weylWord (rootPairFamily S α) α₀ a * rootPairFamily S α α₀ u *
          (D₁).weylWord (rootPairFamily S α) α₀ (-a) =
        rootPairFamily S α (α₀).opposite (-((a : k) ^ (-2 : ℤ)) * u)
      rw [weylWord_rootPairFamily_upper, weylWord_rootPairFamily_upper, rootPairFamily_upper,
        rootPairFamily_lower, SteinbergTorusCover.weylLift_neg,
        SteinbergTorusCover.conj_weylLift_rootLift]
    · change (D₁).weylWord (rootPairFamily S α) (α₀).opposite a *
          rootPairFamily S α (α₀).opposite u *
          (D₁).weylWord (rootPairFamily S α) (α₀).opposite (-a) =
        rootPairFamily S α α₀ (-((a : k) ^ (-2 : ℤ)) * u)
      rw [weylWord_rootPairFamily_lower, weylWord_rootPairFamily_lower, rootPairFamily_upper,
        rootPairFamily_lower, SteinbergTorusCover.weylLift_neg,
        SteinbergTorusCover.conj_weylLift_rootLift,
        (chevalleySteinbergData CD .atLeastTwo).opposite_involutive α]

/-- The homomorphism from the Steinberg group of `SL₂` to `E` with `x₊(t) ↦ x̃_α(t)` and
`x₋(t) ↦ x̃_{−α}(t)`. -/
def rootPairHom : TypeASteinbergGroup 1 k →* E :=
  SteinbergGroup.evaluate D₁ (rootPairFamily S α) (rootPairFamily_satisfiesSteinbergRelations S α)

theorem rootPairHom_upper (t : k) :
    rootPairHom S α (SteinbergGroup.rootGenerator D₁ α₀ t) = S.rootLift α t := by
  rw [rootPairHom, SteinbergGroup.evaluate_rootGenerator, rootPairFamily_upper]

theorem rootPairHom_lower (t : k) :
    rootPairHom S α (SteinbergGroup.rootGenerator D₁ (α₀).opposite t) =
      S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite α) t := by
  rw [rootPairHom, SteinbergGroup.evaluate_rootGenerator, rootPairFamily_lower]

/-- The torus word `h(a)` at the upper root goes to the coroot section `s_α(a)`. -/
theorem rootPairHom_torusWord (a : kˣ) :
    rootPairHom S α (SteinbergGroup.torusWord D₁ α₀ a) = S.corootSection α a := by
  rw [SteinbergPresentationData.map_torusWord, SteinbergTorusCover.corootSection_eq]
  simp only [rootPairHom, SteinbergGroup.evaluate_rootGenerator]
  rw [SteinbergPresentationData.torusWord, weylWord_rootPairFamily_upper,
    weylWord_rootPairFamily_upper]

/-- The homomorphism `rootPairHom S α` lies over `rootSL2Hom q M α`. -/
theorem rightHom_comp_rootPairHom :
    S.extension.rightHom.comp (rootPairHom S α) =
      (rootSL2Hom q M α).comp (typeASteinbergProjection 1 k) := by
  apply SteinbergGroup.hom_ext
  intro β t
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, typeASteinbergProjection_rootGenerator]
  rcases TypeARankOne.root_eq_positive_or_opposite β with rfl | rfl
  · rw [rootPairHom_upper, SteinbergTorusCover.rightHom_rootLift,
      PinnedRankOne.typeARootPoint_simple, rootSL2Hom_upper]
  · rw [rootPairHom_lower, SteinbergTorusCover.rightHom_rootLift,
      PinnedRankOne.typeARootPoint_opposite_simple, rootSL2Hom_lower]

variable (hcoc : ∀ a b : kˣ, S.corootSection α a * S.corootSection α b =
  S.corootSection α (a * b) *
    S.extension.inl (MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot (q.indexEquiv α))))

include hcoc in
/-- Under Steinberg's cocycle formula at `α`, the torus defect at the upper root goes to
`{a, b}^{Q(α^∨)}`. -/
theorem rootPairHom_torusDefect (a b : kˣ) :
    rootPairHom S α (SteinbergGroup.torusDefect D₁ α₀ a b) =
      S.extension.inl (MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot (q.indexEquiv α))) := by
  have hdef : SteinbergGroup.torusDefect D₁ α₀ a b =
      SteinbergGroup.torusWord D₁ α₀ a * SteinbergGroup.torusWord D₁ α₀ b *
        (SteinbergGroup.torusWord D₁ α₀ (a * b))⁻¹ := rfl
  have hcen : S.extension.inl
      (MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot (q.indexEquiv α))) ∈
        Subgroup.center E :=
    S.central ⟨_, rfl⟩
  rw [hdef, map_mul, map_mul, map_inv, rootPairHom_torusWord, rootPairHom_torusWord,
    rootPairHom_torusWord, hcoc, mul_inv_eq_iff_eq_mul,
    (Subgroup.mem_center_iff.mp hcen (S.corootSection α (a * b)))]

end RootPair

/-! ### The kernel of the Steinberg group of `SL₂` -/

section Kernel

/-- The symbols generate the symplectic symbol group. -/
theorem closure_range_symbol (F : Type u) [Field F] :
    Subgroup.closure (Set.range fun x : Fˣ × Fˣ => SymplecticSteinbergK2.symbol x.1 x.2) = ⊤ := by
  set H := Subgroup.closure
    (Set.range fun x : Fˣ × Fˣ => SymplecticSteinbergK2.symbol (F := F) x.1 x.2)
  have hmk : (QuotientGroup.mk' H : SymplecticSteinbergK2 F →* SymplecticSteinbergK2 F ⧸ H) =
      1 := by
    apply SymplecticSteinbergK2.hom_ext
    intro a b
    rw [MonoidHom.one_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_closure ⟨(a, b), rfl⟩
  refine eq_top_iff.mpr fun x _ => ?_
  have hx := DFunLike.congr_fun hmk x
  rwa [MonoidHom.one_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx

/-- Homomorphisms from the symplectic symbol group to any group are determined by the
symbols. -/
theorem symplecticSteinbergK2_hom_ext {F : Type u} [Field F] {A : Type*} [Group A]
    {f g : SymplecticSteinbergK2 F →* A}
    (hfg : ∀ a b : Fˣ, f (SymplecticSteinbergK2.symbol a b) = g (SymplecticSteinbergK2.symbol a b)) :
    f = g :=
  MonoidHom.eq_of_eqOn_dense (closure_range_symbol F) (by
    rintro _ ⟨x, rfl⟩
    exact hfg x.1 x.2)

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)
  (α : q.pinning.rootIndex)
  (hcoc : ∀ a b : kˣ, S.corootSection α a * S.corootSection α b =
    S.corootSection α (a * b) *
      S.extension.inl (MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot (q.indexEquiv α))))

include hcoc in
/-- On the kernel of the projection of the Steinberg group of `SL₂` onto `SL(2, k)`, Kubota's
Steinberg lift and `rootPairHom S α` take values in the images of one and the same class of
`K₂(k)`. -/
theorem exists_inl_of_mem_ker {g : TypeASteinbergGroup 1 k}
    (hg : g ∈ (typeASteinbergProjection 1 k).ker) :
    ∃ c : MilnorK2 k,
      kubotaSteinbergLift (rootKubotaSymbol Q α) g = inl (kubotaCocycle (rootKubotaSymbol Q α)) c ∧
        rootPairHom S α g = S.extension.inl c := by
  obtain ⟨-, e, he⟩ := typeARankOneMatsumotoKernel.{u} k
  let θ : TypeASteinbergGroup 1 k →* KubotaCover (rootKubotaSymbol Q α) × E :=
    (kubotaSteinbergLift (rootKubotaSymbol Q α)).prod (rootPairHom S α)
  let incl : MilnorK2 k →* KubotaCover (rootKubotaSymbol Q α) × E :=
    (inl (kubotaCocycle (rootKubotaSymbol Q α))).prod S.extension.inl
  let lam : SymplecticSteinbergK2 k →* MilnorK2 k :=
    SymplecticSteinbergK2.lift (kubotaSteinbergCocycle (rootKubotaSymbol Q α))
  have hext : θ.comp ((typeASteinbergProjection 1 k).ker.subtype.comp e.toMonoidHom) =
      incl.comp lam := by
    apply symplecticSteinbergK2_hom_ext
    intro a b
    have hsym : (kubotaSteinbergCocycle (rootKubotaSymbol Q α)) a b =
        MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot (q.indexEquiv α)) := by
      rw [kubotaSteinbergCocycle_apply, rootKubotaSymbol, milnorSymbolZPow_apply, zpow_neg,
        inv_inv]
    have hea : (e (SymplecticSteinbergK2.symbol a b) : TypeASteinbergGroup 1 k) =
        SteinbergGroup.torusDefect D₁ α₀ a b :=
      he α₀ ⟨0, rfl⟩ a b
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, hea]
    rw [SymplecticSteinbergK2.lift_symbol, hsym]
    exact Prod.ext (kubotaSteinbergLift_torusDefect_rootKubotaSymbol Q α a b)
      (rootPairHom_torusDefect S α hcoc a b)
  refine ⟨lam (e.symm ⟨g, hg⟩), ?_⟩
  have hθ := DFunLike.congr_fun hext (e.symm ⟨g, hg⟩)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
    Subgroup.coe_subtype] at hθ
  exact ⟨congrArg Prod.fst hθ, congrArg Prod.snd hθ⟩

end Kernel

/-! ### Kubota's cover as a quotient of `K₂(k) × St₁` -/

section Quotient

variable {k : Type u} [Field k] (κ : SteinbergSymbol k (MilnorK2 k))

/-- The homomorphism `K₂(k) × St₁ → K`, `(c, g) ↦ inl c · L(g)`, where `L` is Kubota's
Steinberg lift. -/
def kubotaPairHom : MilnorK2 k × TypeASteinbergGroup 1 k →* KubotaCover κ :=
  (inl (kubotaCocycle κ)).noncommCoprod (kubotaSteinbergLift κ)
    (fun c _ => Subgroup.mem_center_iff.mp (kubotaCover_inl_mem_center κ c) _ |>.symm)

theorem kubotaPairHom_apply (y : MilnorK2 k × TypeASteinbergGroup 1 k) :
    kubotaPairHom κ y = inl (kubotaCocycle κ) y.1 * kubotaSteinbergLift κ y.2 :=
  rfl

theorem projection_kubotaPairHom (y : MilnorK2 k × TypeASteinbergGroup 1 k) :
    projection (kubotaCocycle κ) (kubotaPairHom κ y) = typeASteinbergProjection 1 k y.2 := by
  rw [kubotaPairHom_apply, map_mul, projection_inl, one_mul, ← MonoidHom.comp_apply,
    projection_comp_kubotaSteinbergLift]

theorem kubotaPairHom_surjective : Function.Surjective (kubotaPairHom κ) := by
  intro x
  obtain ⟨g, hg⟩ := typeASteinbergProjection_surjective 1 k (projection (kubotaCocycle κ) x)
  have hker : x * (kubotaSteinbergLift κ g)⁻¹ ∈ (projection (kubotaCocycle κ)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply,
      projection_comp_kubotaSteinbergLift, hg, mul_inv_cancel]
  rw [← range_inl_eq_ker_projection] at hker
  obtain ⟨c, hc⟩ := hker
  exact ⟨(c, g), by rw [kubotaPairHom_apply, hc, inv_mul_cancel_right]⟩

end Quotient

section Construction

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)
  (α : q.pinning.rootIndex)

/-- The homomorphism `K₂(k) × St₁ → E`, `(c, g) ↦ S.inl c · rootPairHom S α g`. -/
def coverPairHom : MilnorK2 k × TypeASteinbergGroup 1 k →* E :=
  S.extension.inl.noncommCoprod (rootPairHom S α)
    (fun c _ => Subgroup.mem_center_iff.mp (S.central ⟨c, rfl⟩) _ |>.symm)

theorem coverPairHom_apply (y : MilnorK2 k × TypeASteinbergGroup 1 k) :
    coverPairHom S α y = S.extension.inl y.1 * rootPairHom S α y.2 :=
  rfl

variable (hcoc : ∀ a b : kˣ, S.corootSection α a * S.corootSection α b =
  S.corootSection α (a * b) *
    S.extension.inl (MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot (q.indexEquiv α))))

include hcoc in
/-- The kernel of `(c, g) ↦ inl c · L(g)` lies in the kernel of
`(c, g) ↦ S.inl c · rootPairHom S α g`. -/
theorem ker_kubotaPairHom_le :
    (kubotaPairHom (rootKubotaSymbol Q α)).ker ≤ (coverPairHom S α).ker := by
  rintro ⟨c, g⟩ hy
  have hy' : kubotaPairHom (rootKubotaSymbol Q α) (c, g) = 1 := hy
  have hg : g ∈ (typeASteinbergProjection 1 k).ker := by
    rw [MonoidHom.mem_ker]
    have := congrArg (projection (kubotaCocycle (rootKubotaSymbol Q α))) hy'
    rwa [projection_kubotaPairHom, map_one] at this
  obtain ⟨c', hL, hφ⟩ := exists_inl_of_mem_ker S α hcoc hg
  rw [kubotaPairHom_apply, hL, ← map_mul] at hy'
  have hcc : c * c' = 1 := inl_injective (kubotaCocycle (rootKubotaSymbol Q α)) (hy'.trans
    (map_one _).symm)
  rw [MonoidHom.mem_ker, coverPairHom_apply]
  change S.extension.inl c * rootPairHom S α g = 1
  rw [hφ, ← map_mul, hcc, map_one]

/-- The homomorphism from Kubota's cover for `{a, b}^{−Q(α^∨)}` to `E` induced by
`(c, g) ↦ S.inl c · rootPairHom S α g` on the quotient of `K₂(k) × St₁` by the kernel of
`(c, g) ↦ inl c · L(g)`. -/
def rootKubotaHom : KubotaCover (rootKubotaSymbol Q α) →* E :=
  (QuotientGroup.lift _ (coverPairHom S α) (ker_kubotaPairHom_le S α hcoc)).comp
    (QuotientGroup.quotientKerEquivOfSurjective _
      (kubotaPairHom_surjective (rootKubotaSymbol Q α))).symm.toMonoidHom

theorem rootKubotaHom_kubotaPairHom (y : MilnorK2 k × TypeASteinbergGroup 1 k) :
    rootKubotaHom S α hcoc (kubotaPairHom (rootKubotaSymbol Q α) y) = coverPairHom S α y := by
  have hsymm : (QuotientGroup.quotientKerEquivOfSurjective _
      (kubotaPairHom_surjective (rootKubotaSymbol Q α))).symm
        (kubotaPairHom (rootKubotaSymbol Q α) y) = (y : _ ⧸ _) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [rootKubotaHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hsymm,
    QuotientGroup.lift_mk]

theorem rootKubotaHom_kubotaSteinbergLift (g : TypeASteinbergGroup 1 k) :
    rootKubotaHom S α hcoc (kubotaSteinbergLift (rootKubotaSymbol Q α) g) = rootPairHom S α g := by
  have h1 := rootKubotaHom_kubotaPairHom S α hcoc (1, g)
  rwa [kubotaPairHom_apply, coverPairHom_apply, map_one, map_one, one_mul, one_mul] at h1

theorem rootKubotaHom_inl (b : MilnorK2 k) :
    rootKubotaHom S α hcoc (inl (kubotaCocycle (rootKubotaSymbol Q α)) b) =
      S.extension.inl b := by
  have h1 := rootKubotaHom_kubotaPairHom S α hcoc (b, 1)
  rwa [kubotaPairHom_apply, coverPairHom_apply, map_one, map_one, mul_one, mul_one] at h1

theorem rootKubotaHom_upper (t : k) :
    rootKubotaHom S α hcoc
        (sectionMap (kubotaCocycle (rootKubotaSymbol Q α)) (SplitExistence.sl2Upper t)) =
      S.rootLift α t := by
  rw [← PinnedRankOne.typeARootPoint_simple, ← kubotaSteinbergLift_rootGenerator,
    rootKubotaHom_kubotaSteinbergLift, rootPairHom_upper]

theorem rootKubotaHom_lower (t : k) :
    rootKubotaHom S α hcoc
        (sectionMap (kubotaCocycle (rootKubotaSymbol Q α)) (SplitExistence.sl2Lower t)) =
      S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite α) t := by
  rw [← PinnedRankOne.typeARootPoint_opposite_simple, ← kubotaSteinbergLift_rootGenerator,
    rootKubotaHom_kubotaSteinbergLift, rootPairHom_lower]

theorem rightHom_rootKubotaHom (x : KubotaCover (rootKubotaSymbol Q α)) :
    S.extension.rightHom (rootKubotaHom S α hcoc x) =
      rootSL2Hom q M α (projection (kubotaCocycle (rootKubotaSymbol Q α)) x) := by
  obtain ⟨⟨c, g⟩, rfl⟩ := kubotaPairHom_surjective (rootKubotaSymbol Q α) x
  rw [rootKubotaHom_kubotaPairHom, coverPairHom_apply, projection_kubotaPairHom, map_mul,
    S.extension.rightHom_inl, one_mul, ← MonoidHom.comp_apply, rightHom_comp_rootPairHom,
    MonoidHom.comp_apply]

include hcoc in
/-- **Restriction to the `SL₂` of a root, given Steinberg's cocycle formula at that root.** -/
theorem exists_rootKubotaHom :
    ∃ f : KubotaCover (rootKubotaSymbol Q α) →* E,
      (∀ x, S.extension.rightHom (f x) =
        rootSL2Hom q M α (projection (kubotaCocycle (rootKubotaSymbol Q α)) x)) ∧
      (∀ b, f (inl (kubotaCocycle (rootKubotaSymbol Q α)) b) = S.extension.inl b) ∧
      (∀ t : k, f (sectionMap (kubotaCocycle (rootKubotaSymbol Q α))
        (SplitExistence.sl2Upper t)) = S.rootLift α t) ∧
      (∀ t : k, f (sectionMap (kubotaCocycle (rootKubotaSymbol Q α))
        (SplitExistence.sl2Lower t)) =
          S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite α) t) :=
  ⟨rootKubotaHom S α hcoc, rightHom_rootKubotaHom S α hcoc, rootKubotaHom_inl S α hcoc,
    rootKubotaHom_upper S α hcoc, rootKubotaHom_lower S α hcoc⟩

end Construction

end RootKubotaRestriction

/-- **Restriction to the `SL₂` of a root** (Brylinski–Deligne §11.1, (11.1.4)–(11.1.5)),
given `CorootSectionCocycleStatement`. -/
theorem rootKubotaRestriction_of_corootSectionCocycle
    (hC : CorootSectionCocycleStatement.{u, v}) : RootKubotaRestrictionStatement.{u, v} := by
  intro k _ G D C _ _ p d π h q CD M Q δ E _ S α
  exact RootKubotaRestriction.exists_rootKubotaHom S α (hC S α)

/-- **Restriction to the `SL₂` of a root** (Brylinski–Deligne §11.1, (11.1.4)–(11.1.5)).
For every cover `S` of `G(k)` by `K₂(k)` and every root `α` of `C`, Kubota's cover for
`{a, b}^{−Q(α^∨)}` maps to `S` over `rootSL2Hom q M α`, as the identity on `K₂(k)`, with
`x₊(t) ↦ x̃_α(t)` and `x₋(t) ↦ x̃_{−α}(t)`. -/
theorem rootKubotaRestriction : RootKubotaRestrictionStatement.{u, v} :=
  rootKubotaRestriction_of_corootSectionCocycle corootSectionCocycleStatement_holds

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
