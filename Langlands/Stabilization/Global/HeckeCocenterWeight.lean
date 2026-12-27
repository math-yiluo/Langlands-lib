import Langlands.Stabilization.Global.HeckeWeightedTransfer
import Langlands.Stabilization.Geometric.Descent.IntegralLevels
import Langlands.Global.AdelicLocalDensity

/-! # The adelic character for a change of auxiliary embedding -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 3500000
open CategoryTheory AlgebraicGeometry Filter
open scoped Classical CategoryTheory.MonObj Topology
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.Endoscopy.Data
open Realization.QuasiSplitAuxiliary Realization.QuasiSplitAuxiliary.Attached
open AdelicGroupPoints

namespace Langlands.Stabilization.Global.HeckeAuxiliaryRead
variable {F : Type} [Field F] [NumberField F]
  {S : Setting F} {d : S.Datum} {R : Realization d}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {T T' : TransferSetup R ζ}
  {Y : HeckeStage F}
  {E' : TransferData (T'.withSource T.sourceLevels)}
  {m : T'.aux.Map T.aux} (P : TransferSetup.WeightedPullback (T := T) (T' := T') m)
  (B : Chart E' Y)

section Truncation
local instance : DecidableEq (Place F) := Classical.decEq _

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  (χ : AdelicGroupPoints F G →ₜ* ℂˣ) (x : AdelicGroupPoints F G)

theorem truncated (V : Finset (Place F)) :
    χ (truncate F G V x) = ∏ v ∈ V, χ (ofPlace F G v (atPlace F G v x)) := by
  induction V using Finset.induction_on with
  | empty => simp
  | insert v V hv ih =>
    rw [truncate_insert F G V x v hv, map_mul, ih, Finset.prod_insert hv]

theorem product_of_trivial_outside (V : Finset (Place F))
    (h : ∀ v ∉ V, χ (ofPlace F G v (atPlace F G v x)) = 1) :
    (∏ v ∈ V, χ (ofPlace F G v (atPlace F G v x))) = χ x := by
  have hlim := ((map_continuous χ).tendsto x).comp (tendsto_truncate F G x)
  have he : (fun _ : Finset (Place F) => ∏ v ∈ V, χ (ofPlace F G v (atPlace F G v x))) =ᶠ[atTop]
      (χ ∘ fun s => truncate F G s x) := by
    filter_upwards [eventually_ge_atTop V] with s hs
    rw [Function.comp_apply, truncated]
    exact Finset.prod_subset hs fun v _ hv => h v hv
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' he) hlim

end Truncation

/-- The character in the local operators is evaluated on the inclusion
of a single place into the finer group. -/
def LocalWeight (χ : AdelicGroupPoints F T'.aux.group.G →ₜ* ℂˣ) : Prop :=
  ∀ v y, P.χ v y = χ (insertComponent T'.aux.H T'.aux.index v y)

theorem inserted (G : GlobalKGroup F) (i : G.Index) (v : Place F)
    (x : AdelicGroupPoints F (G.component i).G) :
    letI := (G.component i).reductive.isAffineHom
    letI := isAffine_of_isAffineHom (G.component i).G.X.hom
    insertComponent G i v (((G.localization v).component i).atPlace x) =
      ofPlace F _ v (atPlace F _ v x) := by
  let := (G.component i).reductive.isAffineHom
  let := isAffine_of_isAffineHom (G.component i).G.X.hom
  unfold insertComponent
  rw [MonoidHom.comp_apply, ← ComponentLocalization.fromPlacePoints_atPlace,
    ComponentLocalization.toPlacePoints_fromPlacePoints]

def points (x : AdelicGroupPoints F T'.aux.group.G) (v : Place F) :
    (T'.aux.localTarget v).points :=
  ((T'.aux.H.localization v).component T'.aux.index).atPlace x

theorem integral_weight (E' : TransferData (T'.withSource T.sourceLevels))
    (x : AdelicGroupPoints F T'.aux.group.G) :
    ∃ V : Finset (Place F), ∀ v ∉ V, P.χ v (points (T' := T') x v) = 1 := by
  obtain ⟨I,hI⟩ := P.integral
  have ha : ∀ᶠ p : FinitePlace F in cofinite,
      points (T' := T') x (.inr p) ∈ T'.aux.H.integral p (T'.aux.localIndex (.inr p)) :=
    ((T'.aux.H.identification T'.aux.index).restricted (points (T' := T') x)).mp
      ⟨x, fun _ => rfl⟩
  have hb := eventually_cofinite.mp ha
  refine ⟨I ∪ E'.exceptional ∪ hb.toFinset.image Sum.inr ∪ Finset.univ.image Sum.inl, ?_⟩
  intro v hv
  cases v with
  | inl w => exact False.elim (hv (Finset.mem_union_right _ (by simp)))
  | inr p =>
    simp only [Finset.mem_union, Finset.mem_image, Sum.inr.injEq, exists_eq_right,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv
    have hi : Sum.inr p ∉ I := fun h => hv (.inl (.inl (.inl h)))
    have he : Sum.inr p ∉ E'.exceptional := fun h => hv (.inl (.inl (.inr h)))
    apply ((hI _ hi).1 _ _).2
    change points (T' := T') x (.inr p) ∈ T'.targetLevels.K _ _
    rw [show T'.targetLevels.K (.inr p) (T'.aux.localIndex (.inr p)) = _ from
      E'.good.targetIntegral p he _]
    exact by_contra fun h => hv (.inl (.inr h))

theorem scalar_product (V : Finset (Place F)) (h : ∀ w, Sum.inl w ∈ V)
    (x : AdelicGroupPoints F T'.aux.group.G) :
    (∏ i : blocks V, scalar P (points (T' := T') x) i) =
      ((∏ v ∈ V, P.χ v (points (T' := T') x v)) : ℂˣ).val := by
  have hl : V.toLeft = Finset.univ := by ext w; simp [h w]
  have hr : blocks V = insert none (V.toRight.image some) := by ext i; cases i <;> simp
  rw [Finset.prod_coe_sort (f := scalar P (points (T' := T') x)), hr,
    Finset.prod_insert (by simp), Finset.prod_image (Option.some_injective _).injOn,
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight, hl, Units.val_mul, Units.coe_prod,
    Units.coe_prod]
  rfl

theorem factors_of_local {χ : AdelicGroupPoints F T'.aux.group.G →ₜ* ℂˣ}
    (hχ : LocalWeight P χ) : Factors P B (χ.comp (AdelicGroupPoints.map F _ _ B.iso.hom)) := by
  intro x
  let y := AdelicGroupPoints.map F _ _ B.iso.hom x
  obtain ⟨V,hV⟩ := integral_weight P E' y
  refine ⟨E'.indices ∪ blocks V, fun I hI => ?_⟩
  obtain ⟨h₁,h₂⟩ := Finset.union_subset_iff.mp hI
  obtain ⟨U,hU,he⟩ := E'.stage_surjective ⟨I,h₁⟩
  have hi : ∀ w, Sum.inl w ∈ U := fun w => hU (E'.good.admissible.infinite_mem w)
  have he' : blocks U = I := congrArg Subtype.val he
  subst I
  have hv : V ⊆ U := by
    rintro (w | p) hp
    · exact hi w
    · exact (some_mem_blocks U p).mp (h₂ ((some_mem_blocks V p).mpr hp))
  let := T'.aux.group.reductive.isAffineHom
  let := isAffine_of_isAffineHom T'.aux.group.G.X.hom
  have heq (v : Place F) : P.χ v (points (T' := T') y v) =
      χ (ofPlace F _ v (atPlace F _ v y)) := by
    rw [hχ]
    exact congrArg χ (inserted T'.aux.H T'.aux.index v y)
  refine (scalar_product P U hi y).trans (congrArg Units.val ?_)
  simp only [heq]
  apply product_of_trivial_outside χ y U
  intro v hn
  rw [← heq]
  exact hV _ fun hm => hn (hv hm)

def ofLocal (χ : AdelicGroupPoints F T'.aux.group.G →ₜ* ℂˣ) (hχ : LocalWeight P χ)
    (hr : ∀ a, χ (rational F _ a) = 1) (hu : ∀ x, ‖(χ x : ℂ)‖ = 1) : Weight P B where
  character := χ.comp (AdelicGroupPoints.map F _ _ B.iso.hom)
  rational := by
    rintro _ ⟨a,rfl⟩
    exact (congrArg χ (DFunLike.congr_fun (rational_naturality F Y.G B.iso.hom) a).symm).trans
      (hr _)
  unitary := fun x => hu _
  product := factors_of_local P B hχ

section Cocenter
variable {pair : GlobalTorusPairingFamily F S.W} {C A : R.QuasiSplitAuxiliary}
  {p : Attached pair C} {q : Attached pair A} {h : Attached.Hom p q}
  {e : Z.Z.toGrp ⟶ S.twist.star.G}
  {J : CentralDualProjection S.projection.toMonoidHom S.dualModel e}
  {U : Side p ζ J} {V : Side q ζ J}
  (L : h.Cocenter) (s : TransferLevels S.G)
  (k : h.CentralMap U.central V.central U.projection V.projection)
  {M : S.WeilModel} (hn : M.Normalized pair) (H : L.Analytic s U V)
  {N : TransferData ((U.setup s).withSource (V.setup s).sourceLevels)}
  (B' : Chart N Y)

/-- In the direct parameter convention the weight on functions is
the inverse of the character attached to the ratio cocycle. -/
def cocenter (hu : ∀ x, ‖(L.character x : ℂ)‖ = 1) :
    Weight (L.weighted s k hn H) B' :=
  ofLocal (L.weighted s k hn H) B' L.character⁻¹
    (fun _ _ => rfl)
    (fun a => (congrArg Inv.inv (L.automorphic hn a)).trans inv_one)
    (fun x => by
      change ‖((L.character x)⁻¹ : ℂˣ).val‖ = 1
      simp
      exact hu x)

theorem cocenter_value (hu : ∀ x, ‖(L.character x : ℂ)‖ = 1) (x : AdelicGroupPoints F Y.G) :
    (cocenter L s k hn H B' hu).character x =
      (L.character (AdelicGroupPoints.map F _ _ B'.iso.hom x))⁻¹ := rfl

variable {X : HeckeStage F} {E : TransferData (V.setup s)} (A' : Chart E X)
  (c : E.AuxiliaryComparison (T' := U.setup s) N Realization.Auxiliary.stronglyRegularStatement
    (L.weighted s k hn H)) (a : E.Hypotheses) (b : N.Hypotheses)

def onAuxiliary (g : (V.setup s).target.Test E.exceptional) (x : AdelicGroupPoints F A.group.G) :
    ℂ := (A'.read g).val (AdelicGroupPoints.map F _ _ A'.iso.inv x)

theorem pull_value (hu : ∀ x, ‖(L.character x : ℂ)‖ = 1)
    (g : (V.setup s).target.Test E.exceptional) (x : AdelicGroupPoints F Y.G) :
    (B'.read ((c.target a b).adelic E.indices N.indices g)).val x =
      L.pull (onAuxiliary s A' g) (AdelicGroupPoints.map F _ _ B'.iso.hom x) := by
  refine (evaluate c a b A' B' (cocenter L s k hn H B' hu).product g x).trans ?_
  have hp : AdelicGroupPoints.map F _ _ (projection A' B' h.toMap) x =
      AdelicGroupPoints.map F _ _ A'.iso.inv (AdelicGroupPoints.map F _ _ h.map
        (AdelicGroupPoints.map F _ _ B'.iso.hom x)) :=
    (Attached.Hom.adelic_comp B'.iso.hom (h.map ≫ A'.iso.inv) x).trans
      (Attached.Hom.adelic_comp h.map A'.iso.inv _)
  exact congrArg (fun y => ((cocenter L s k hn H B' hu).character x).val * (A'.read g).val y) hp

end Cocenter

/-- Reindex a source test while retaining all reference vectors. -/
def reindex {A : PlaceTests F} {I : Finset (Place F)} (J : Finset (Place F)) (x : A.Test I) :
    A.Test J :=
  RestrictedTensor.change (K := ℂ) (blocks I) (blocks J) A.unit A.unit
    (Eventually.of_forall fun _ => rfl) x

theorem reindex_trans {A : PlaceTests F} {I : Finset (Place F)} (J K : Finset (Place F))
    (x : A.Test I) : reindex K (reindex J x) = reindex K x :=
  DFunLike.congr_fun (RestrictedTensor.change_trans (K := ℂ) (blocks I) (blocks J) (blocks K)
    A.unit A.unit A.unit (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)) x

variable {pair : GlobalTorusPairingFamily F S.W} {C : R.QuasiSplitAuxiliary}
  {p : Attached pair C} {e : Z.Z.toGrp ⟶ S.twist.star.G}
  {J : CentralDualProjection S.projection.toMonoidHom S.dualModel e}
  {U : Side p ζ J} {M : S.WeilModel} {s : TransferLevels S.G}
  {N : TransferData (U.setup s)} {X : HeckeStage F}

/-- A choice of auxiliary group dominated by the fixed finer one.
The comparison uses the normalized operators of the ratio cocycle. -/
structure Choice (hn : M.Normalized pair) (N : TransferData (U.setup s)) (X : HeckeStage F) where
  group : R.QuasiSplitAuxiliary
  attachment : Attached pair group
  side : Side attachment ζ J
  hom : Attached.Hom p attachment
  L : hom.Cocenter
  unitary : ∀ x, ‖(L.character x : ℂ)‖ = 1
  central : hom.CentralMap U.central side.central U.projection side.projection
  analytic : L.Analytic s U side
  E : TransferData (side.setup s)
  inputs : E.Hypotheses
  chart : Chart E X
  comparison : E.AuxiliaryComparison (T' := U.setup s) N Realization.Auxiliary.stronglyRegularStatement
    (L.weighted s central hn analytic)

namespace Choice
variable {hn : M.Normalized pair} (Q : Choice hn N X) (b : N.Hypotheses)
  (B₀ : Chart N Y)

abbrev Test := (Q.side.setup s).target.Test Q.E.exceptional

def lift (b : N.Hypotheses) (g : Q.Test) : (U.setup s).target.Test N.exceptional :=
  (Q.comparison.target Q.inputs b).adelic Q.E.indices N.indices g

def change (b : N.Hypotheses) (B₀ : Chart N Y) : HeckeTwist X Y :=
  HeckeAuxiliaryRead.twist Q.comparison Q.inputs b Q.chart B₀
    (cocenter Q.L s Q.central hn Q.analytic B₀ Q.unitary)

theorem formula (g : Q.Test) (x : AdelicGroupPoints F Y.G) :
    (B₀.read (Q.lift b g)).val x =
      Q.L.pull (onAuxiliary s Q.chart g) (AdelicGroupPoints.map F _ _ B₀.iso.hom x) :=
  pull_value Q.L s Q.central hn Q.analytic B₀ Q.chart Q.comparison Q.inputs b Q.unitary g x

variable {I : Finset (Place F)} (f : (s.tests ζ).Test I)

theorem source :
    Q.comparison.source.adelic Q.E.indices N.indices (reindex (A := s.tests ζ) Q.E.exceptional f) =
      reindex (A := s.tests ζ) N.exceptional f :=
  (PlaceTests.Source.identification_adelic Q.comparison.ordinary Q.E.indices N.indices
    (reindex (A := s.tests ζ) Q.E.exceptional f)).trans (reindex_trans Q.E.exceptional N.exceptional f)

theorem transferred {g : Q.Test} (hg : IsTransfer Q.E (reindex (A := s.tests ζ) Q.E.exceptional f) g) :
    IsTransfer N (reindex (A := s.tests ζ) N.exceptional f) (Q.lift b g) := by
  exact Eq.mp (congrArg (fun u => IsTransfer N u (Q.lift b g)) (Q.source f))
    (Q.comparison.adelic Q.inputs b hg)

def Matches (g : Q.Test) : Prop :=
  IsTransfer Q.E (reindex (A := s.tests ζ) Q.E.exceptional f) g

theorem exists_match : ∃ g, Q.Matches f g :=
  Q.E.exists_transfer Q.inputs (reindex (A := s.tests ζ) Q.E.exceptional f)

/-- Transfer to the common group, with the formula on actual adelic points. -/
def Lifted (b : N.Hypotheses) (B₀ : Chart N Y) (g : Q.Test) : Prop :=
  IsTransfer N (reindex (A := s.tests ζ) N.exceptional f) (Q.lift b g) ∧
    ∀ x, (B₀.read (Q.lift b g)).val x =
      Q.L.pull (onAuxiliary s Q.chart g) (AdelicGroupPoints.map F _ _ B₀.iso.hom x)

theorem lifted {g : Q.Test} (hg : Q.Matches f g) : Q.Lifted f b B₀ g :=
  ⟨Q.transferred b f hg, Q.formula b B₀ g⟩

open Langlands.Stabilization.Ordinary.Spectral DiscreteInduction
universe w u
variable {Idx Idy : Type u} {Dg : Diagram.{w,u} F Idx} {Dg' : Diagram.{w,u} F Idy}
  {D : HeckeDiagram Dg} {D' : HeckeDiagram Dg'} {i : Idx} {j : Idy}

theorem stable (Q : Choice hn N (D.X i)) (B₀ : Chart N (D'.X j))
    (h : D.Inputs) (h' : D'.Inputs) (hq : (Dg'.site j).S.G.toMultipleGroup.IsQuasiSplit)
    (t : ℝ) (ht : 0 ≤ t) (hc : HeckeDiagram.Change D D' t i j (Q.change b B₀))
    {g : Q.Test} {g' : (U.setup s).target.Test N.exceptional}
    (hg : IsTransfer Q.E (reindex (A := s.tests ζ) Q.E.exceptional f) g)
    (hg' : IsTransfer N (reindex (A := s.tests ζ) N.exceptional f) g') :
    D.residual i t (Q.chart.read g) = D'.residual j t (B₀.read g') := by
  exact residual Q.comparison Q.inputs b h h' hq Q.chart B₀
    (cocenter Q.L s Q.central hn Q.analytic B₀ Q.unitary) t ht hc hg
    (Eq.mpr (congrArg (fun u => IsTransfer N u g') (Q.source f)) hg')

variable {Idz : Type u} {Dg₀ : Diagram.{w,u} F Idz} {D₀ : HeckeDiagram Dg₀} {j₀ : Idz}

theorem common (Q : Choice hn N (D.X i)) (Q' : Choice hn N (D'.X j))
    (B₀ : Chart N (D₀.X j₀)) (h : D.Inputs) (h' : D'.Inputs) (h₀ : D₀.Inputs)
    (hq : (Dg₀.site j₀).S.G.toMultipleGroup.IsQuasiSplit)
    (t : ℝ) (ht : 0 ≤ t) (hc : HeckeDiagram.Change D D₀ t i j₀ (Q.change b B₀))
    (hc' : HeckeDiagram.Change D' D₀ t j j₀ (Q'.change b B₀))
    {g : Q.Test} {g' : Q'.Test} (hg : Q.Matches f g) (hg' : Q'.Matches f g') :
    D.residual i t (Q.chart.read g) = D'.residual j t (Q'.chart.read g') := by
  have hl := Q.transferred b f hg
  exact (Q.stable b f B₀ h h₀ hq t ht hc hg hl).trans
    (Q'.stable b f B₀ h' h₀ hq t ht hc' hg' hl).symm

end Choice
end Langlands.Stabilization.Global.HeckeAuxiliaryRead

namespace Langlands.Stabilization.Global
open Langlands.Stabilization.Ordinary.Spectral DiscreteInduction HeckeAuxiliaryRead
universe w u

/-- Independence of the auxiliary choice through a common finer group
using the pullbacks of the two cocenter characters. -/
def HeckeCocenterWeightStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {S : Setting F} {d : S.Datum} {R : Realization d}
    {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
    {pair : GlobalTorusPairingFamily F S.W} {C : R.QuasiSplitAuxiliary}
    {p : Attached pair C} {e : Z.Z.toGrp ⟶ S.twist.star.G}
    {J : CentralDualProjection S.projection.toMonoidHom S.dualModel e}
    {U : Side p ζ J} {M : S.WeilModel} (hn : M.Normalized pair) (s : TransferLevels S.G)
    (N : TransferData (U.setup s)) (b : N.Hypotheses)
    {Idx Idy Idz : Type u} {Dg : Diagram.{w,u} F Idx} {Dg' : Diagram.{w,u} F Idy}
    {Dg₀ : Diagram.{w,u} F Idz} (D : HeckeDiagram Dg) (D' : HeckeDiagram Dg')
    (D₀ : HeckeDiagram Dg₀) (i : Idx) (j : Idy) (j₀ : Idz)
    (Q : HeckeAuxiliaryRead.Choice hn N (D.X i)) (Q' : HeckeAuxiliaryRead.Choice hn N (D'.X j))
    (B₀ : Chart N (D₀.X j₀)),
    D.Inputs → D'.Inputs → D₀.Inputs → (Dg₀.site j₀).S.G.toMultipleGroup.IsQuasiSplit →
    ∀ t, 0 ≤ t → HeckeDiagram.Change D D₀ t i j₀ (Q.change b B₀) →
      HeckeDiagram.Change D' D₀ t j j₀ (Q'.change b B₀) →
    ∀ {I : Finset (Place F)} (f : (s.tests ζ).Test I),
      (∃ g, Q.Matches f g) ∧ (∃ g', Q'.Matches f g') ∧
      ∀ g g', Q.Matches f g → Q'.Matches f g' →
        Q.Lifted f b B₀ g ∧ Q'.Lifted f b B₀ g' ∧
        D.residual i t (Q.chart.read g) = D'.residual j t (Q'.chart.read g')

end Langlands.Stabilization.Global
