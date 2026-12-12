import Langlands.Geometry.EtaleFrobeniusPointTraceMate
import WeilConjectures.Mathlib.CategoryTheory.Adjunction.CompositionIso
import WeilConjectures.TraceFormula.ExceptionalKunnethFunctoriality
import WeilConjectures.TraceFormula.OpenPieceCoherence

/-! # Restriction of an exceptional mate along an open immersion -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory Limits
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open LambdaAdicRealization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "U[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "L[" f "]" => boundedConstructibleLowerShriek ℓ f
local notation "H[" f "]" => boundedConstructibleUpperShriek ℓ f
local notation "A[" f "]" => boundedConstructibleUpperShriekAdjunction ℓ f
local notation "LC[" j ", " f "]" => boundedConstructibleLowerShriekComp_padicAlgCl ℓ j f
local notation "HC[" j ", " f "]" => boundedConstructibleUpperShriekComp_padicAlgCl ℓ j f
local notation "O[" f "]" => boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ f
local notation "BC[" s "]" => boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ s

/-- The counit for the open adjunction `Rj_! ⊣ Lj^*`. -/
def openTraceCounit {Y : SeparatedFiniteType Ω} {Z : Over (Spec (.of Ω))}
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (j : Z ⟶ Y.base) [IsOpenImmersion j.left] (K : Realized ℓ Y.base.left) :
    (L[j]).obj ((U[j]).obj K) ⟶ K :=
  ((A[j]).ofNatIsoRight (O[j])).counit.app K

/-- Pull back a morphism to the exceptional inverse image along an open immersion. -/
def openRestrictedMate {X Y Z : SeparatedFiniteType Ω}
    (j : Z.base ⟶ Y.base) [IsOpenImmersion j.left] (f : Y.base ⟶ X.base)
    {K : Realized ℓ Y.base.left} {M : Realized ℓ X.base.left}
    (m : K ⟶ (H[f]).obj M) :
    (U[j]).obj K ⟶ (H[j ≫ f]).obj M :=
  (U[j]).map m ≫ (O[j]).inv.app ((H[f]).obj M) ≫ (HC[j, f]).inv.app M

/-- The trace restricted along an open immersion by its extension-by-zero counit. -/
def openRestrictedTrace {X Y Z : SeparatedFiniteType Ω}
    (j : Z.base ⟶ Y.base) [IsOpenImmersion j.left] (f : Y.base ⟶ X.base)
    {K : Realized ℓ Y.base.left} {M : Realized ℓ X.base.left}
    (t : (L[f]).obj K ⟶ M) : (L[j ≫ f]).obj ((U[j]).obj K) ⟶ M :=
  (LC[j, f]).hom.app ((U[j]).obj K) ≫ (L[f]).map (openTraceCounit j K) ≫ t

set_option maxHeartbeats 650000 in
/-- The exceptional mate of the restricted trace is the open restriction of the mate. -/
theorem openRestrictedTrace_homEquiv {X Y Z : SeparatedFiniteType Ω}
    (j : Z.base ⟶ Y.base) [IsOpenImmersion j.left] (f : Y.base ⟶ X.base)
    {K : Realized ℓ Y.base.left} {M : Realized ℓ X.base.left}
    (t : (L[f]).obj K ⟶ M) :
    (A[j ≫ f]).homEquiv _ _ (openRestrictedTrace j f t) =
      openRestrictedMate j f ((A[f]).homEquiv K M t) := by
  let m := openRestrictedMate j f ((A[f]).homEquiv K M t)
  have h := Adjunction.conjugateIsoEquiv_symm_inv_app_comp_map_homEquiv_symm_comp_counit
    (A[j ≫ f]) (A[j]) (A[f]) (HC[j, f]) m
  simp only [m, openRestrictedMate, Category.assoc, Iso.inv_hom_id_app] at h
  dsimp only [Functor.comp_obj] at h
  rw [Category.comp_id] at h
  have hc : ((A[j]).homEquiv _ _).symm
      ((U[j]).map ((A[f]).homEquiv K M t) ≫ (O[j]).inv.app ((H[f]).obj M)) =
      openTraceCounit j K ≫ (A[f]).homEquiv K M t := by
    rw [← Adjunction.homEquiv_ofNatIsoRight_symm_apply, Adjunction.homEquiv_counit]
    exact (((A[j]).ofNatIsoRight (O[j])).counit.naturality ((A[f]).homEquiv K M t))
  have he : ((conjugateIsoEquiv (A[j ≫ f]) ((A[j]).comp (A[f]))).symm
      (HC[j, f])).inv = (LC[j, f]).hom := by
    rw [boundedConstructibleUpperShriekComp_padicAlgCl, Equiv.symm_apply_apply, Iso.symm_inv]
  have ht : (L[f]).map ((A[f]).homEquiv K M t) ≫ (A[f]).counit.app M = t := by
    exact ((A[f]).homEquiv K M).symm_apply_apply t
  rw [hc, he, Functor.map_comp, Category.assoc, ht] at h
  apply ((A[j ≫ f]).homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  exact h

set_option maxHeartbeats 650000 in
/-- Compact-support base change commutes with the open counit on any coefficient. -/
theorem openTraceCounit_baseChange {Y Z Y' : SeparatedFiniteType Ω}
    {Z' : Over (Spec (.of Ω))} [LocallyOfFiniteType Z'.hom] [QuasiCompact Z'.hom]
    [IsSeparated Z'.hom]
    {j : Z.base ⟶ Y.base} {a : Y'.base ⟶ Y.base}
    {j' : Z' ⟶ Y'.base} {z : Z' ⟶ Z.base}
    [IsOpenImmersion j.left] [IsOpenImmersion j'.left] (sq : IsPullback z j' j a)
    (K : Realized ℓ Y.base.left) :
    (U[a]).map (openTraceCounit j K) =
      (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq).app ((U[j]).obj K) ≫
        (L[j']).map ((boundedConstructiblePullbackSquareComparison Λ ℓ
          sq.toCommSq.flip).hom.app K) ≫ openTraceCounit j' ((U[a]).obj K) := by
  have hbase := boundedConstructibleLowerShriekBaseChange_padicAlgCl_of_isOpenImmersion ℓ sq
    ((U[j]).obj K)
  have h := Adjunction.exchangeLeft_app_comp_map_counit_app
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction Λ ℓ j)
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction Λ ℓ j')
    (boundedConstructiblePullbackSquareComparison Λ ℓ sq.toCommSq.flip) K
  rw [← boundedConstructibleOpenImmersionLowerShriekBaseChange'_eq_exchangeLeft Λ ℓ
    sq.toCommSq] at h
  rw [openTraceCounit, openTraceCounit, counit_app_ofNatIsoRight_upperShriekIsoUpperStar,
    counit_app_ofNatIsoRight_upperShriekIsoUpperStar, Functor.map_comp, ← hbase]
  simp only [Category.assoc]
  rw [h, reassoc_of% (boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek_padicAlgCl
    ℓ j').hom.naturality ((boundedConstructiblePullbackSquareComparison Λ ℓ
      sq.toCommSq.flip).hom.app K)]

private def openSectionInclusion {Y' : SeparatedFiniteType Ω} {X' Z' : Over (Spec (.of Ω))}
    [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
    [LocallyOfFiniteType Z'.hom] [QuasiCompact Z'.hom] [IsSeparated Z'.hom]
    (b : Z' ⟶ Y'.base) [IsOpenImmersion b.left]
    (p : Y'.base ⟶ X') {q : Z' ⟶ X'} (hbp : b ≫ p = q)
    {E : Realized ℓ Z'.left ⥤ Realized ℓ X'.left} (η : E ⟶ L[q])
    (K : Realized ℓ Y'.base.left) :
    E.obj ((U[b]).obj K) ⟶ (L[p]).obj K :=
  η.app ((U[b]).obj K) ≫ (boundedConstructibleLowerShriekCompOfEq ℓ hbp).hom.app _ ≫
    (L[p]).map (openTraceCounit b K)

/-- Include the coefficient on an open section into the compactly supported direct image
along the fibre map. -/
def pointSheetInclusion {Y' : SeparatedFiniteType Ω}
    (b : RationalPoint Y'.base) [IsOpenImmersion b.left] (K : Realized ℓ Y'.base.left) :
    (U[b]).obj K ⟶ (L[toPoint Y'.base]).obj K :=
  openSectionInclusion b (toPoint Y'.base) (toPoint_ext _ (𝟙 (point Ω)))
    (boundedConstructibleLowerShriekId ℓ (point Ω)).inv K

private theorem pasteTrace {D : Type*} [Category D]
    {P₀ P₁ P₂ Q₀ Q₁ Q₂ Q₃ Q₄ R : D}
    {l₁ : P₀ ⟶ P₁} {l₂ : P₁ ⟶ P₂} {s : P₀ ⟶ Q₀} {d : Q₀ ⟶ Q₁}
    {α : P₁ ⟶ Q₂} {v : Q₂ ⟶ Q₁} {w : Q₁ ⟶ Q₃} {e : Q₃ ⟶ Q₄}
    {E : Q₂ ⟶ Q₄} {β : P₂ ⟶ Q₄} {β' : Q₄ ⟶ P₂} (t : P₂ ⟶ R)
    (hpaste : s ≫ d = l₁ ≫ α ≫ v) (hcounit : E = v ≫ w ≫ e)
    (hnat : l₂ ≫ β = α ≫ E) (hinv : β ≫ β' = 𝟙 P₂) :
    l₁ ≫ l₂ ≫ t = s ≫ d ≫ w ≫ e ≫ β' ≫ t := by
  rw [reassoc_of% hpaste, ← reassoc_of% hcounit, ← reassoc_of% hnat, reassoc_of% hinv]

set_option maxHeartbeats 300000 in
private theorem openRestrictedTrace_map {X Y Z Y' : SeparatedFiniteType Ω}
    {X' Z' : Over (Spec (.of Ω))}
    [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
    [LocallyOfFiniteType Z'.hom] [QuasiCompact Z'.hom] [IsSeparated Z'.hom]
    (j : Z.base ⟶ Y.base) [IsOpenImmersion j.left] (f : Y.base ⟶ X.base)
    (z : Z' ⟶ Z.base) (b : Z' ⟶ Y'.base) [IsOpenImmersion b.left]
    (a : Y'.base ⟶ Y.base)
    (p : Y'.base ⟶ X') (q : Z' ⟶ X') (x : X' ⟶ X.base)
    (sj : IsPullback z b j a) (sf : IsPullback a p f x)
    (sq : IsPullback z q (j ≫ f) x) (hbp : b ≫ p = q)
    {K : Realized ℓ Y.base.left} {M : Realized ℓ X.base.left}
    (t : (L[f]).obj K ⟶ M) :
    haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sf
    let c := (boundedConstructiblePullbackSquareComparison Λ ℓ sj.toCommSq.flip).hom.app K
    let lb := boundedConstructibleLowerShriekCompOfEq ℓ hbp
    (U[x]).map (openRestrictedTrace j f t) =
      (BC[sq]).app ((U[j]).obj K) ≫ lb.hom.app ((U[z]).obj ((U[j]).obj K)) ≫
        (L[p]).map ((L[b]).map c) ≫
        (L[p]).map (openTraceCounit b ((U[a]).obj K)) ≫
        (asIso (BC[sf])).inv.app K ≫ (U[x]).map t := by
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sf
  let lb := boundedConstructibleLowerShriekCompOfEq ℓ hbp
  have hb := boundedConstructibleLowerShriekBaseChange_padicAlgCl_paste_vert_of_eq ℓ
    sq sj sf hbp rfl ((U[j]).obj K)
  have hrfl : boundedConstructibleLowerShriekCompOfEq ℓ (rfl : j ≫ f = j ≫ f) = LC[j, f] := by
    simp only [boundedConstructibleLowerShriekCompOfEq, eqToIso_refl, Iso.refl_trans]
  rw [hrfl] at hb
  change (BC[sq]).app ((U[j]).obj K) ≫ lb.hom.app ((U[z]).obj ((U[j]).obj K)) = _ at hb
  have ho := congrArg (L[p]).map (openTraceCounit_baseChange sj K)
  simp only [Functor.map_comp] at ho
  have hn := (BC[sf]).naturality (openTraceCounit j K)
  dsimp only [Functor.comp_map] at hn
  have hcancel : (BC[sf]).app K ≫ (asIso (BC[sf])).inv.app K = 𝟙 _ :=
    (asIso (BC[sf])).hom_inv_id_app K
  simp only [openRestrictedTrace, Functor.map_comp]
  exact pasteTrace ((U[x]).map t) hb ho hn hcancel

private theorem includeSheet_of_paste {D E : Type*} [Category D] [Category E] {V F G : D ⥤ E}
    (η : V ⟶ F) (δ : F ⟶ G) {S T : D} {P Q R : E}
    (c : S ⟶ T) (e : P ≅ F.obj S) (l : P ⟶ R) (d : G.obj T ⟶ Q) (t : Q ⟶ R)
    (h : l = e.hom ≫ δ.app S ≫ G.map c ≫ d ≫ t) :
    η.app S ≫ e.inv ≫ l = V.map c ≫ (η.app T ≫ δ.app T ≫ d) ≫ t := by
  rw [h, Iso.inv_hom_id_assoc, ← δ.naturality_assoc, ← Category.assoc (η.app S),
    ← η.naturality, Category.assoc]
  simp only [Category.assoc]

set_option maxHeartbeats 300000 in
private theorem openRestrictedTrace_include {X Y Z Y' : SeparatedFiniteType Ω}
    {X' Z' : Over (Spec (.of Ω))}
    [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
    [LocallyOfFiniteType Z'.hom] [QuasiCompact Z'.hom] [IsSeparated Z'.hom]
    (j : Z.base ⟶ Y.base) [IsOpenImmersion j.left] (f : Y.base ⟶ X.base)
    (z : Z' ⟶ Z.base) (b : Z' ⟶ Y'.base) [IsOpenImmersion b.left]
    (a : Y'.base ⟶ Y.base)
    (p : Y'.base ⟶ X') (q : Z' ⟶ X') (x : X' ⟶ X.base)
    (sj : IsPullback z b j a) (sf : IsPullback a p f x)
    (sq : IsPullback z q (j ≫ f) x) (hbp : b ≫ p = q)
    {E : Realized ℓ Z'.left ⥤ Realized ℓ X'.left} (η : E ⟶ L[q])
    {K : Realized ℓ Y.base.left} {M : Realized ℓ X.base.left}
    (t : (L[f]).obj K ⟶ M) :
    haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sf
    haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
    η.app ((U[z]).obj ((U[j]).obj K)) ≫
        (asIso (BC[sq])).inv.app ((U[j]).obj K) ≫ (U[x]).map (openRestrictedTrace j f t) =
      E.map ((boundedConstructiblePullbackSquareComparison Λ ℓ sj.toCommSq.flip).hom.app K) ≫
        openSectionInclusion b p hbp η ((U[a]).obj K) ≫
        (asIso (BC[sf])).inv.app K ≫ (U[x]).map t := by
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sf
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  let c := (boundedConstructiblePullbackSquareComparison Λ ℓ sj.toCommSq.flip).hom.app K
  let lb := boundedConstructibleLowerShriekCompOfEq ℓ hbp
  let e := (asIso (BC[sq])).app ((U[j]).obj K)
  let d := (L[p]).map (openTraceCounit b ((U[a]).obj K))
  exact includeSheet_of_paste η lb.hom c e ((U[x]).map (openRestrictedTrace j f t)) d
    ((asIso (BC[sf])).inv.app K ≫ (U[x]).map t)
    (openRestrictedTrace_map j f z b a p q x sj sf sq hbp t)

/-- Pulling a restricted trace to a point fibre amounts to including the open sheet
and applying the pullback of the trace. -/
abbrev PointTracePastingStatement {X Y Z Y' : SeparatedFiniteType Ω}
    (j : Z.base ⟶ Y.base) [IsOpenImmersion j.left] (f : Y.base ⟶ X.base)
    (z : RationalPoint Z.base) (b : RationalPoint Y'.base) [IsOpenImmersion b.left]
    (a : Y'.base ⟶ Y.base)
    (sj : IsPullback z b j a) (sf : IsPullback a (toPoint Y'.base) f (z ≫ (j ≫ f)))
    (sq : IsPullback z (𝟙 (point Ω)) (j ≫ f) (z ≫ (j ≫ f)))
    {K : Realized ℓ Y.base.left} {M : Realized ℓ X.base.left}
    (t : (L[f]).obj K ⟶ M) : Prop :=
  haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sf
  haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  (boundedConstructibleLowerShriekId ℓ (point Ω)).inv.app ((U[z]).obj ((U[j]).obj K)) ≫
      (asIso (BC[sq])).inv.app ((U[j]).obj K) ≫
      (U[z ≫ (j ≫ f)]).map (openRestrictedTrace j f t) =
    (boundedConstructiblePullbackSquareComparison Λ ℓ sj.toCommSq.flip).hom.app K ≫
      pointSheetInclusion b ((U[a]).obj K) ≫
      (asIso (BC[sf])).inv.app K ≫ (U[z ≫ (j ≫ f)]).map t

set_option maxHeartbeats 150000 in
/-- Vertical pasting for compact-support base change followed by the open counit. -/
theorem openRestrictedTrace_include_point {X Y Z Y' : SeparatedFiniteType Ω}
    (j : Z.base ⟶ Y.base) [IsOpenImmersion j.left] (f : Y.base ⟶ X.base)
    (z : RationalPoint Z.base) (b : RationalPoint Y'.base) [IsOpenImmersion b.left]
    (a : Y'.base ⟶ Y.base)
    (sj : IsPullback z b j a) (sf : IsPullback a (toPoint Y'.base) f (z ≫ (j ≫ f)))
    (sq : IsPullback z (𝟙 (point Ω)) (j ≫ f) (z ≫ (j ≫ f)))
    {K : Realized ℓ Y.base.left} {M : Realized ℓ X.base.left}
    (t : (L[f]).obj K ⟶ M) :
    haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sf
    haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
    (boundedConstructibleLowerShriekId ℓ (point Ω)).inv.app ((U[z]).obj ((U[j]).obj K)) ≫
        (asIso (BC[sq])).inv.app ((U[j]).obj K) ≫
        (U[z ≫ (j ≫ f)]).map (openRestrictedTrace j f t) =
      (boundedConstructiblePullbackSquareComparison Λ ℓ sj.toCommSq.flip).hom.app K ≫
        pointSheetInclusion b ((U[a]).obj K) ≫
        (asIso (BC[sf])).inv.app K ≫ (U[z ≫ (j ≫ f)]).map t :=
  openRestrictedTrace_include j f z b a
    (toPoint Y'.base) (𝟙 (point Ω)) (z ≫ (j ≫ f)) sj sf sq (toPoint_ext _ _)
    (boundedConstructibleLowerShriekId ℓ (point Ω)).inv t

set_option maxHeartbeats 150000 in
/-- The point-fibre counit of the restricted exceptional mate pulls back the restricted trace. -/
theorem openRestrictedMate_pointFibre {X Y Z : SeparatedFiniteType Ω}
    (j : Z.base ⟶ Y.base) [IsOpenImmersion j.left] (f : Y.base ⟶ X.base)
    (z : RationalPoint Z.base)
    (sq : IsPullback z (𝟙 (point Ω)) (j ≫ f) (z ≫ (j ≫ f)))
    {K : Realized ℓ Y.base.left} {M : Realized ℓ X.base.left}
    (t : (L[f]).obj K ⟶ M) :
    haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
    (U[z]).map (openRestrictedMate j f ((A[f]).homEquiv K M t)) ≫
        pointFibreCounit (ℓ := ℓ) (X := X) (Y := Z) (j ≫ f) z sq M =
      (boundedConstructibleLowerShriekId ℓ (point Ω)).inv.app ((U[z]).obj ((U[j]).obj K)) ≫
        (asIso (BC[sq])).inv.app ((U[j]).obj K) ≫
        (U[z ≫ (j ≫ f)]).map (openRestrictedTrace j f t) := by
  rw [← openRestrictedTrace_homEquiv j f t]
  exact pointFibreTraceMate (ℓ := ℓ) (X := X) (Y := Z) (j ≫ f) z sq
    (openRestrictedTrace j f t)

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
