import Langlands.Endoscopy.Weighted.NonstandardCentralizers
import Langlands.Endoscopy.Weighted.DiagramRootScaleProof
import Langlands.Endoscopy.Weighted.EllipticLiftCentersProof

/-! # The two operations on Levi subgroups from the nonstandard root descriptions -/

namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u v w

/-! ### Cuts by coroot equations -/

section Cuts

variable {B : BasedDatum.{0,0,0}}

/-- Membership in a cut, unfolded. -/
theorem mem_cutByCoroots {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : V →ₗ[ℝ] DualDirections B) (R : Submodule ℝ V) {Φ : Set B.Y} {x : V} :
    x ∈ cutByCoroots B a R Φ ↔ x ∈ R ∧ ∀ y ∈ Φ, a x y = 0 :=
  Iff.rfl

/-- The image of a cut under the coordinate map is the cut of the image. -/
theorem map_cutByCoroots {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : V →ₗ[ℝ] DualDirections B) (R : Submodule ℝ V) (Φ : Set B.Y) :
    (cutByCoroots B a R Φ).map a = cutByCoroots B LinearMap.id (R.map a) Φ := by
  ext v
  constructor
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, h⟩
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨x, ⟨hx, h⟩, rfl⟩

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (a : E →ₗ[ℝ] DualDirections B) (R : Submodule ℝ E)

/-- A centralizer space is the cut by those equations of `Φ` which vanish on `U`. -/
theorem centralizerSpace_eq_cut (Φ : Set B.Y) (U : Submodule ℝ E) :
    centralizerSpace B a R Φ U = cutByCoroots B a R {y | y ∈ Φ ∧ ∀ u ∈ U, a u y = 0} := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun y hy => h y hy.1 hy.2⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun y hy hU => h y ⟨hy, hU⟩⟩

/-- A cut by equations taken from `Ψ` is fixed by the centralizer operation of `Ψ`. -/
theorem centralizerSpace_cut {Φ Ψ : Set B.Y} (h : Φ ⊆ Ψ) :
    centralizerSpace B a R Ψ (cutByCoroots B a R Φ) = cutByCoroots B a R Φ := by
  ext x
  constructor
  · rintro ⟨hx, hc⟩
    exact ⟨hx, fun y hy => hc y (h hy) fun u hu => hu.2 y hy⟩
  · intro hx
    exact ⟨hx.1, fun y _ hU => hU x hx⟩

end Cuts

/-! ### Real directions of an intersection of torus kernels -/

/-- The annihilator of a sum of lattices is the intersection of the annihilators. -/
theorem latticeAnnihilator_sup {Y : Type*} [AddCommGroup Y] (A C : AddSubgroup Y) :
    latticeAnnihilator (A ⊔ C) = latticeAnnihilator A ⊓ latticeAnnihilator C := by
  apply le_antisymm
  · exact le_inf (fun χ hχ k hk => hχ k (le_sup_left (a := A) (b := C) hk))
      (fun χ hχ k hk => hχ k (le_sup_right (a := A) (b := C) hk))
  · rintro χ ⟨hA, hC⟩ k hk
    have hle : A ⊔ C ≤ Subgroup.toAddSubgroup' χ.ker :=
      sup_le (fun x hx => MonoidHom.mem_ker.mpr (hA (Multiplicative.ofAdd x) hx))
        (fun x hx => MonoidHom.mem_ker.mpr (hC (Multiplicative.ofAdd x) hx))
    have hk : k ∈ χ.ker := hle hk
    exact MonoidHom.mem_ker.mp hk

/-- Adding the character equations of `Φ` to a subgroup cut out by characters
imposes exactly the equations of `Φ` on its real directions. -/
theorem torusDirections_inf_closure {B : BasedDatum.{0,0,0}} (S : Subgroup (DualTorus B))
    (Φ : Set B.Y) (hS : IsTorusKernel B S) :
    torusDirections B (S ⊓ latticeAnnihilator (AddSubgroup.closure Φ)) =
      cutByCoroots B LinearMap.id (torusDirections B S) Φ := by
  obtain ⟨A, rfl⟩ := hS
  rw [← latticeAnnihilator_sup]
  ext v
  rw [mem_cutByCoroots, mem_torusDirections_latticeAnnihilator,
    mem_torusDirections_latticeAnnihilator]
  constructor
  · intro h
    exact ⟨fun y hy => h y (AddSubgroup.mem_sup_left hy),
      fun y hy => h y (AddSubgroup.mem_sup_right (AddSubgroup.subset_closure hy))⟩
  · rintro ⟨hA, hΦ⟩ y hy
    have hle : A ⊔ AddSubgroup.closure Φ ≤ v.ker :=
      sup_le (fun z hz => AddMonoidHom.mem_ker.mpr (hA z hz))
        ((AddSubgroup.closure_le _).mpr fun z hz => AddMonoidHom.mem_ker.mpr (hΦ z hz))
    exact AddMonoidHom.mem_ker.mp (hle hy)

/-! ### The matched coroot equations -/

namespace NonstandardCentralizers

variable {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {E : Type u} {Λ : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : EllipticDiagram.{0,0,u,v,w} (DualTorus D) (DualTorus B) E Λ}
  {C : EllipticCenterGeometry D K B Γ X} (N : NonstandardCentralizers C)

/-- On the base space, the barred value of a matched coroot is the epsilon value
multiplied by the positive integral multiplier of the root table. -/
theorem eval_matched (q : X.twisted.toLiftCoset.Lift) {x : E} (hx : x ∈ X.aR)
    (i : (N.diagram q).A.I) :
    C.a x ((N.diagram q).T.e₂
        ((N.diagram q).F.datum.coroot ((N.diagram q).table.matchRoot i))) =
      ((N.diagram q).table.multiplier i : ℝ) *
        N.r x ((N.diagram q).T.e₁ ((N.diagram q).A.datum.coroot i)) := by
  have h := (diagramRootScale (N.diagram q).T (N.diagram q).table i).2.2.1
  rw [(N.diagram q).quotient, (N.diagram q).projection] at h
  change C.h x (C.f _) = _
  rw [← N.coordinates x hx, AddMonoidHom.comp_apply, h, map_nsmul, nsmul_eq_mul]

/-- On the base space, a matched pair of coroot equations has the same solutions. -/
theorem eval_matched_eq_zero_iff (q : X.twisted.toLiftCoset.Lift) {x : E} (hx : x ∈ X.aR)
    (i : (N.diagram q).A.I) :
    C.a x ((N.diagram q).T.e₂
        ((N.diagram q).F.datum.coroot ((N.diagram q).table.matchRoot i))) = 0 ↔
      N.r x ((N.diagram q).T.e₁ ((N.diagram q).A.datum.coroot i)) = 0 := by
  have hk : ((N.diagram q).table.multiplier i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (diagramRootScale (N.diagram q).T (N.diagram q).table i).1.ne'
  rw [N.eval_matched q hx i, mul_eq_zero, or_iff_right hk]

/-- A cut of the base space by first coroots is the cut by the matched second coroots. -/
theorem cut_first (q : X.twisted.toLiftCoset.Lift) (I : Set (N.diagram q).A.I) :
    cutByCoroots C.Mε.datum N.r X.aR ((N.diagram q).first I) =
      cutByCoroots B C.a X.aR ((N.diagram q).second ((N.diagram q).table.matchRoot '' I)) := by
  ext x
  rw [mem_cutByCoroots, mem_cutByCoroots]
  refine and_congr_right fun hx => ?_
  simp only [AmbientRootDiagram.first, AmbientRootDiagram.second, Set.forall_mem_image]
  exact forall₂_congr fun i _ => (N.eval_matched_eq_zero_iff q hx i).symm

/-- The second coroots vanishing on a barred Levi space are the images of `kept`. -/
theorem second_kept (q : X.twisted.toLiftCoset.Lift) (L : Λ) :
    {y | y ∈ (N.diagram q).second Set.univ ∧ ∀ u ∈ X.aL L, C.a u y = 0} =
      (N.diagram q).second ((N.diagram q).kept L) := by
  ext y
  constructor
  · rintro ⟨⟨_, ⟨i, -, rfl⟩, rfl⟩, h⟩
    exact ⟨_, ⟨i, h, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, h, rfl⟩, rfl⟩
    exact ⟨⟨_, ⟨i, Set.mem_univ i, rfl⟩, rfl⟩, h⟩

/-- The forward epsilon space is cut out by the kept barred endoscopic coroots. -/
theorem aε_forward (q : X.twisted.toLiftCoset.Lift) (L : Λ) :
    X.aε q (X.forward q L) =
      cutByCoroots B C.a X.aR ((N.diagram q).second ((N.diagram q).kept L)) := by
  rw [N.epsSpace, N.cut_first, N.forward]

end NonstandardCentralizers

/-! ### Real directions of the barred centres -/

section Barred

variable {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {E : Type u} {Λ : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : EllipticDiagram.{0,0,u,v,w} (DualTorus D) (DualTorus B) E Λ}
  (C : EllipticCenterGeometry D K B Γ X)
include C

/-- The coordinate map factors through the two restrictions of the barred projection. -/
theorem EllipticCenterGeometry.map_a_factored (U : Submodule ℝ E) :
    U.map C.a = ((U.map C.h).map (restrictDirections (D := D) (B := K) C.i)).map
      (restrictDirections (D := K) (B := B) C.j) := by
  have ha : C.a = ((restrictDirections (D := K) (B := B) C.j).comp
      (restrictDirections (D := D) (B := K) C.i)).comp C.h :=
    LinearMap.ext fun _ => rfl
  rw [ha, Submodule.map_comp, Submodule.map_comp]

/-- The fixed Levi centre of the barred endoscopic group has the directions of
the fixed Levi centre of the barred group. -/
theorem EllipticCenterGeometry.torusDirections_M' (L : Λ) :
    torusDirections B (X.barred L).M' = torusDirections B (X.barred L).fixedM := by
  have hMM' : (X.barred L).M ≤ (X.barred L).M' :=
    (((ellipticLiftCenters B Γ).2 (X.barred L) (C.barred L) (C.barredLevis L)).2
      (C.ordinary L)).1
  rw [← (C.ordinary L).M]
  exact le_antisymm (torusDirections_le_of_relIndex_ne_zero B (X.barred L).levi_elliptic)
    (torusDirections_mono hMM')

/-- The base space maps onto the directions of the fixed Levi centre of `H̄`. -/
theorem EllipticCenterGeometry.map_aR (L : Λ) :
    X.aR.map C.a = torusDirections B (X.barred L).M' := by
  rw [C.map_a_factored, C.barredBase L, ← C.second L, (C.projection L).restrictR, C.targetR L,
    C.torusDirections_M' L]

/-- A barred Levi space maps onto the directions of the barred fixed centre. -/
theorem EllipticCenterGeometry.map_aL (L : Λ) :
    (X.aL L).map C.a = torusDirections B (X.barred L).G := by
  rw [C.map_a_factored, C.barredSpace L, ← C.second L, (C.projection L).restrictL, C.targetL L,
    (C.ordinary L).G]

end Barred

/-- The nonstandard root descriptions give the linear centralizer spaces with the
entire second coroot system as ambient subsystem. -/
theorem nonstandardCentralizers (D K B : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ]
    (E : Type u) (Λ : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    NonstandardCentralizersStatement.{u, v, w} D K B Γ E Λ := by
  refine ⟨fun S Φ hS => torusDirections_inf_closure S Φ hS, fun X C N => ?_⟩
  have hsub : ∀ q, (N.diagram q).second Set.univ ⊆ Set.range B.datum.coroot := fun q => by
    rw [AmbientRootDiagram.second, Set.image_univ]
    exact (N.diagram q).subsystem
  have hM' : ∀ L, IsTorusKernel B (X.barred L).M' := fun L =>
    (leviCenterProduct B _ _ ((C.barredLevis L).induced (X.barred L).toLiftCoset.base)).1
  refine ⟨{
    roots := fun q => (N.diagram q).second Set.univ
    subsystem := hsub
    uniqueBar := N.uniqueBar
    uniqueEps := N.uniqueEps
    bar := fun L => ?_
    eps := fun q l => ?_
    forward := fun q L => ?_
    backward := fun q l => ?_
    ambient := C.map_aL
    induced := fun q L => ?_
    diagonal := fun L => ?_
    diagonalInduced := fun q L =>
      (leviCenterProduct B _ _ ((C.barredLevis L).induced _)).2.1 }, fun q => rfl⟩
  · rw [N.barSpace L]
    exact centralizerSpace_cut C.a X.aR (N.barSubset L)
  · show centralizerSpace B C.a X.aR ((N.diagram q).second Set.univ) (X.aε q l) = X.aε q l
    rw [N.epsSpace q l, N.cut_first q]
    exact centralizerSpace_cut C.a X.aR
      (Set.image_mono (Set.image_mono (Set.subset_univ _)))
  · show X.aε q (X.forward q L) =
      centralizerSpace B C.a X.aR ((N.diagram q).second Set.univ) (X.aL L)
    rw [N.aε_forward q L, centralizerSpace_eq_cut, N.second_kept q L]
  · rw [N.barSpace, N.backward, centralizerSpace_eq_cut]
  · rw [N.aε_forward q L, map_cutByCoroots, C.map_aR L, N.induced q L,
      torusDirections_inf_closure _ _ (hM' L)]
  · rw [(C.ordinary L).G]
    exact (leviCenterProduct B _ _ (C.barredLevis L).original).2.1

end Langlands.Endoscopy.Weighted
