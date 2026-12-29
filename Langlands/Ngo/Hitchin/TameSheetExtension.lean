import Langlands.Ngo.Hitchin.TameBranchProduct
import Langlands.Ngo.Hitchin.SheetLoops
import Langlands.Ngo.Local.TameNeutralRootProof
import Langlands.GroupScheme.Loop.NeutralCosetsProof

/-! # Extension of neutral loops from supported units -/

noncomputable section
universe u v w t e
open CategoryTheory AlgebraicGeometry Multiplicative
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.LocalField.TameLaurent
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
open MarkedModification Local

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
  {H₀ : CommGroupScheme X.left} {D : Support (X := X) H₀} {v₀ : D.bad} (d : D.Disc v₀)
  {J K V : CommGroupScheme X.left} {Z : Scheme.{u}} {p : Z ⟶ X.left}
  {G : Type v} [Group G] [Fintype G] {I : Type w} [Fintype I]
  {L : Type t} {M : Type u} {N : Type e} [AddCommGroup M] [AddCommGroup N]
  (E : UnitRestriction p J) (τ : G →* Aut (Over.mk p)) (U : PowerCoordinates J K I)
  (b : Module.Basis I ℤ N) (R : RootDatum L M N) (ρ : Representation ℤ G N)
  (C : PowerCoordinates K V G) (B : C.NeutralNorm (E.inducedAction τ U b ρ))
  {T : Over X.left} (l : T ⟶ Over.mk p) (f : T ⟶ d.overlap)
  {F : Type u} [Field F] (r : Γ(T.left, ⊤) →+* F)

theorem inc_fixed (g : G) :
    B.inc ≫ (E.inducedAction τ U b ρ g).asHom = B.inc := by
  unfold PowerCoordinates.NeutralNorm.inc
  rw [Category.assoc, C.fixedInclusion_act]

/-- The character on one sheet detects loops in the neutral fixed group. -/
theorem loopCharacter_injective [Epi f] (hr : Function.Injective r)
    {O : X.left.Opens} [Etale (p ∣_ O)] (ht : DeckTransitive τ O)
    (hT : Set.range T.hom ⊆ (O : Set X.left)) :
    Function.Injective (d.loopCharacter E U b R l f r B.inc) := by
  intro x y he
  have hfix (z : d.loops B.fixed.group) (g : G) :
      (f ≫ d.loopPoint B.fixed.group z ≫ (CommGroupScheme.groupHom B.inc).hom.hom) ≫
      (CommGroupScheme.groupHom (E.inducedAction τ U b ρ g).asHom).hom.hom =
      f ≫ d.loopPoint B.fixed.group z ≫ (CommGroupScheme.groupHom B.inc).hom.hom := by
    rw [Category.assoc, ← comp_groupHom_comp, inc_fixed]
  apply (d.loopPoint B.fixed.group).injective
  apply (cancel_mono (CommGroupScheme.groupHom B.inc).hom.hom).mp
  apply (cancel_epi f).mp
  apply E.fixed_ext τ U b ρ ht hT l (hfix x) (hfix y)
  intro i
  have hi := DFunLike.congr_fun he (ofAdd (R.toPerfPair.symm (b.coord i)))
  simp only [loopCharacter_apply, MonoidHom.comp_apply, UnitRestriction.sheetCharacter,
    MonoidHom.mk'_apply, dualBasisHom_coord] at hi
  exact Units.map_injective hr hi

variable [IsAlgClosed k] [Algebra (LaurentSeries k) F] [Algebra (PowerSeries k) F]
  [IsScalarTower (PowerSeries k) (LaurentSeries k) F]
  [FiniteDimensional (LaurentSeries k) F] [Module.Free ℤ M]
  {c : Coordinates k F} {ζ : kˣ} {σ : F ≃ₐ[LaurentSeries k] F}

/-- If every integral unit can be realized with cyclic support, a loop
with tame neutral character extends by taking norms of basis columns. -/
theorem extend_of_sheet_units [Epi f] (hr : Function.Injective r)
    {O : X.left.Opens} [Etale (p ∣_ O)] (ht : DeckTransitive τ O)
    (hT : Set.range T.hom ⊆ (O : Set X.left))
    (β : T ⟶ T) (h : G) (s : Module.End ℤ M)
    (hn : (orderOf h : k) ≠ 0) (hs : s ^ orderOf h = 1) (hσ : IsGenerator c ζ σ)
    (hf : β ≫ f = f) (hl : β ≫ l = l ≫ (τ h⁻¹).asIso.hom)
    (hp : ∀ x n, R.toPerfPair (s x) (ρ h n) = R.toPerfPair x n)
    (hβ : ∀ z, r (β.left.appTop z) = σ (r z))
    (hu : ∀ a : (integralClosure (PowerSeries k) F)ˣ, ∃ y : rationalPoints (d.model J),
      let v := d.loopValues E τ l f r (sectionLoop (d.model J) y)
      v 1 = integralUnit k F a ∧ ∀ g, g ∉ Subgroup.zpowers h → v g = 1)
    (z : d.loops B.fixed.group) (hz : tameNeutral c s (d.loopCharacter E U b R l f r B.inc z)) :
    ∃ t, z = sectionLoop (d.model B.fixed.group) t := by
  let ev := d.loopCharacter E U b R l f r B.inc
  obtain ⟨hrot, he, hcol⟩ := d.loopRotation E τ U b R ρ l f r β h s σ hf hl hp hβ
  obtain ⟨q, hq, hne, hpow⟩ := exists_tameNeutral_root hn hs hσ (ev z)
    (he B.inc (inc_fixed E τ U b ρ C B) z) hz
  let x := fun i => R.toPerfPair.symm (b.coord i)
  choose a ha _ using fun i => hne (x i)
  choose y hy using fun i => hu (a i)
  let u := fun i => sectionLoop (d.model J) (y i)
  let v := fun i => d.loopValues E τ l f r (u i)
  let j := fun i => U.column b (b i) ≫ B.norm
  have hmul : (∏ i, ev (d.changeGroup (j i) (u i))) = ev z := by
    apply MonoidHom.ext
    intro m
    rw [MonoidHom.finsetProd_apply]
    change (∏ i, ev (d.changeGroup (j i) (u i)) (ofAdd m.toAdd)) = ev z m
    have hval (i : I) : ev (d.changeGroup (j i) (u i)) (ofAdd m.toAdd) =
        ∏ g, v i g ^ R.toPerfPair m.toAdd (ρ g (b i)) := by
      unfold ev j
      rw [loopCharacter_changeGroup, Category.assoc, B.norm_inc, C.fixedNorm_inclusion]
      exact hcol (u i) (b i) m.toAdd
    simp only [hval]
    rw [branch_product b R ρ h s (Units.map σ.toMonoidHom) hs hp q hq v
      (fun i => hrot (u i)) (fun i => (hy i).1.trans (ha i)) (fun i => (hy i).2)]
    exact DFunLike.congr_fun hpow m
  have hmem : ev z ∈ (ev.comp (sectionLoop (d.model B.fixed.group))).range := by
    rw [← hmul]
    apply Subgroup.prod_mem
    intro i _
    let j' := (GroupScheme.baseChange d.p).map (CommGroupScheme.groupHom (j i))
    exact ⟨rationalPoints.map j' (y i), congrArg ev (targetLoop_sectionLoop j' (y i)).symm⟩
  obtain ⟨t, ht'⟩ := hmem
  exact ⟨t, d.loopCharacter_injective E τ U b R ρ C B l f r hr ht hT ht'.symm⟩

end Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
