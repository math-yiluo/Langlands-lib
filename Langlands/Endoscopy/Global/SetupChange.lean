import Langlands.Endoscopy.Global.AuxiliaryForget
import Langlands.Endoscopy.Global.AuxiliaryChange
import Langlands.Endoscopy.Global.TransferSetup
import Langlands.Endoscopy.Global.TargetChange
import Langlands.Endoscopy.Global.AdelicTransfer

/-! # Change of transfer under change of auxiliary data -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.Stabilization.Geometric

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F]

attribute [local instance] Component.pointTopology

namespace Realization

/-- A point `y` of `G̃'(F_v)` lies over a strongly `G`-regular point: its projection to
`G'(F_v)` is the image of a strongly regular point of `G` under an admissible torus. -/
def Auxiliary.OverStronglyRegular {S : Setting F} {D : S.Datum} {R : Realization D}
    (A : R.Auxiliary) (v : Place F) (y : (A.localTarget v).points) : Prop :=
  ∃ (e : R.AdmissibleTorus v) (t : rationalPoints e.source.torus.toGrp),
    rationalPoints.map e.source.inclusion t = A.localProjectionPoints v y ∧
      S.StronglyRegularAt v (e.point t)

/-- A point of `G̃'(F_v)` over a strongly `G`-regular point is strongly regular in `G̃'_v`. -/
def Auxiliary.StronglyRegularStatement : Prop :=
  ∀ (S : Setting F) (D : S.Datum) (R : Realization D) (A : R.Auxiliary) (v : Place F)
    (y : (A.localTarget v).points), A.OverStronglyRegular v y → (A.localTarget v).StronglyRegular y

variable {S : Setting F} {D : S.Datum} {R : Realization D}

/-- A homomorphism `G̃'_C → G̃'_A` over `G'` between two choices of auxiliary data. -/
structure Auxiliary.Map (C A : R.Auxiliary) where
  map : (C.H.component C.index).G ⟶ (A.H.component A.index).G
  projection_comp : map ≫ A.projection A.index = C.projection C.index

namespace Auxiliary.Map

variable {C A : R.Auxiliary} (m : C.Map A)

/-- The map `G̃'_{C,v} → G̃'_{A,v}` over `F_v`. -/
def localMap (v : Place F) : (C.localTarget v).G ⟶ (A.localTarget v).G :=
  (C.localIso v).inv ≫ (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map m.map ≫
    (A.localIso v).hom

theorem localMap_comp (v : Place F) : m.localMap v ≫ A.localProjection v = C.localProjection v := by
  simp only [localMap, Auxiliary.localProjection]
  rw [← m.projection_comp]
  erw [Functor.map_comp, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  erw [Functor.map_comp]
  conv_rhs => rw [Auxiliary.projection]
  erw [Functor.map_comp]
  rfl

/-- The map `G̃'_C(F_v) → G̃'_A(F_v)` on points. -/
def localPoints (v : Place F) : (C.localTarget v).points →* (A.localTarget v).points :=
  rationalPoints.map (m.localMap v)

theorem localProjectionPoints_localPoints (v : Place F) (y : (C.localTarget v).points) :
    A.localProjectionPoints v (m.localPoints v y) = C.localProjectionPoints v y := by
  simp only [localPoints, Auxiliary.localProjectionPoints]
  rw [QuasiSplitAuxiliary.rationalPoints_map_map, m.localMap_comp]

theorem overStronglyRegular_iff (v : Place F) (y : (C.localTarget v).points) :
    A.OverStronglyRegular v (m.localPoints v y) ↔ C.OverStronglyRegular v y := by
  simp only [OverStronglyRegular, m.localProjectionPoints_localPoints]

theorem isImage_iff (v : Place F) (y' : (C.localTarget v).points) (j : (S.G.localGroup v).Index)
    (y : (S.localComponent v j).points) :
    A.IsImage v (m.localPoints v y') j y ↔ C.IsImage v y' j y := by
  simp only [Auxiliary.IsImage, m.localProjectionPoints_localPoints]

end Auxiliary.Map

/-- A morphism of quasi-split auxiliary data is a map of the underlying auxiliary data. -/
def QuasiSplitAuxiliary.Hom.toMap {C A : R.QuasiSplitAuxiliary} (h : QuasiSplitAuxiliary.Hom C A) :
    C.toAuxiliary.Map A.toAuxiliary where
  map := h.map
  projection_comp := h.projection_comp

theorem QuasiSplitAuxiliary.Hom.toMap_map {C A : R.QuasiSplitAuxiliary}
    (h : QuasiSplitAuxiliary.Hom C A) : h.toMap.map = h.map := rfl

/-- On points, the map of a morphism is its local map. -/
theorem QuasiSplitAuxiliary.Hom.toMap_localPoints {C A : R.QuasiSplitAuxiliary}
    (h : QuasiSplitAuxiliary.Hom C A) (v : Place F) (x : (C.localTarget v).points) :
    h.toMap.localPoints v x = h.localMap v x := rfl

end Realization

namespace TransferSetup

variable {S : Setting F} {D : S.Datum} {R : Realization D} {Z : GlobalCentralTorus S.G}
  {ζ : Z.Character}

/-- The target data of `T'` with the source levels `K`. -/
abbrev withSource (T' : TransferSetup R ζ) (K : TransferLevels S.G) : TransferSetup R ζ :=
  { T' with sourceLevels := K }

@[simp] theorem withSource_aux (T' : TransferSetup R ζ) (K : TransferLevels S.G) :
    (T'.withSource K).aux = T'.aux := rfl

@[simp] theorem withSource_sourceLevels (T' : TransferSetup R ζ) (K : TransferLevels S.G) :
    (T'.withSource K).sourceLevels = K := rfl

theorem withSource_self (T' : TransferSetup R ζ) : T'.withSource T'.sourceLevels = T' := rfl

theorem regular_iff (T : TransferSetup R ζ) (v : Place F) (q : (T.target v).Index) :
    T.regular v q ↔ T.aux.OverStronglyRegular v q.2.val := Iff.rfl

variable {T T' : TransferSetup R ζ}
  (hs : Realization.Auxiliary.StronglyRegularStatement (F := F)) (m : T'.aux.Map T.aux)

theorem overStronglyRegular_row (v : Place F)
    (q : ((T'.withSource T.sourceLevels).locus v).regular) :
    T.aux.OverStronglyRegular v (m.localPoints v q.val.2.val) :=
  (m.overStronglyRegular_iff v _).mpr q.property

/-- The rows of the setup with auxiliary data `C` go to rows of the setup with auxiliary
data `A`: a strongly `G`-regular point of `G̃'_C(F_v)` goes to its image in `G̃'_A(F_v)`. -/
def rowMap (v : Place F) :
    ((T'.withSource T.sourceLevels).locus v).regular → (T.locus v).regular := fun q =>
  ⟨⟨(), ⟨m.localPoints v q.val.2.val, hs S D R T.aux v _ (overStronglyRegular_row m v q)⟩⟩,
    overStronglyRegular_row m v q⟩

theorem rowMap_point (v : Place F) (q : ((T'.withSource T.sourceLevels).locus v).regular) :
    (rowMap hs m v q).val.2.val = m.localPoints v q.val.2.val := rfl

/-- A row and its image under `rowMap` match the same points of `G`. -/
theorem image_rowMap_iff (v : Place F) (q : ((T'.withSource T.sourceLevels).locus v).regular)
    (p : (T.source v).Index) :
    (T.locus v).image (rowMap hs m v q).val p ↔
      ((T'.withSource T.sourceLevels).locus v).image q.val p :=
  m.isImage_iff v _ p.1 p.2.val

/-- The factors of `T` pulled back along `rowMap` and multiplied by the nonvanishing
scalars `c`. -/
def pullbackFactors (v : Place F) (d : (T.locus v).Factors)
    (c : ((T'.withSource T.sourceLevels).locus v).regular → ℂ) (hc : ∀ q, c q ≠ 0) :
    ((T'.withSource T.sourceLevels).locus v).Factors where
  Δ q p := c q * d.Δ (rowMap hs m v q) p
  support q p := by
    rw [mul_ne_zero_iff, d.support, image_rowMap_iff]
    exact ⟨And.right, fun h => ⟨hc q, h⟩⟩
  invariant q p r h := by rw [d.invariant _ _ _ h]

theorem pullbackFactors_Δ (v : Place F) (d : (T.locus v).Factors)
    (c : ((T'.withSource T.sourceLevels).locus v).regular → ℂ) (hc : ∀ q, c q ≠ 0) (q p) :
    (pullbackFactors hs m v d c hc).Δ q p = c q * d.Δ (rowMap hs m v q) p := rfl

/-- Change of auxiliary data at one place. If the factors and the stable orbital integrals for
`T'` are those for `T` at the image row, times the same scalar, a match for `T` is a match for
`T'`. -/
theorem match_of_map (v : Place F) (d : (T.locus v).Factors)
    (d' : ((T'.withSource T.sourceLevels).locus v).Factors) (a : (T.source v).OrbitalInputs)
    (b : (T.target v).StableInputs) (b' : ((T'.withSource T.sourceLevels).target v).StableInputs)
    (r : ∀ q, (T.locus v).Classes q)
    (r' : ∀ q, ((T'.withSource T.sourceLevels).locus v).Classes q)
    (c : ((T'.withSource T.sourceLevels).locus v).regular → ℂ)
    (hΔ : ∀ q p, d'.Δ q p = c q * d.Δ (rowMap hs m v q) p)
    {f : (T.source v).Test} {g : (T.target v).Test}
    {g' : ((T'.withSource T.sourceLevels).target v).Test}
    (hg : ∀ q, b'.orbital q.val g' = c q * b.orbital (rowMap hs m v q).val g)
    (h : ∀ q : (T.locus v).regular, b.orbital q.val g = (LocalLocus.matching d a b r).row q f) :
    ∀ q, b'.orbital q.val g' = (LocalLocus.matching d' a b' r').row q f :=
  LocalLocus.match_of_comparison d d' a b b' r r' (rowMap hs m v) c hΔ hg h

/-- With the pulled-back factors, the row of `T'` at `q` is `c q` times the row of `T` at the
image row. -/
theorem row_pullbackFactors (v : Place F) (d : (T.locus v).Factors)
    (c : ((T'.withSource T.sourceLevels).locus v).regular → ℂ) (hc : ∀ q, c q ≠ 0)
    (a : (T.source v).OrbitalInputs) (b : (T.target v).StableInputs)
    (b' : ((T'.withSource T.sourceLevels).target v).StableInputs)
    (r : ∀ q, (T.locus v).Classes q)
    (r' : ∀ q, ((T'.withSource T.sourceLevels).locus v).Classes q)
    (q : ((T'.withSource T.sourceLevels).locus v).regular) (f : (T.source v).Test) :
    (LocalLocus.matching (pullbackFactors hs m v d c hc) a b' r').row q f =
      c q * (LocalLocus.matching d a b r).row (rowMap hs m v q) f := by
  rw [LocalLocus.row_eq_sum, LocalLocus.row_eq_sum,
    LocalLocus.sum_comparison d (pullbackFactors hs m v d c hc) a (rowMap hs m v) c
      (fun _ _ => rfl) q (r _) (r' q)]
  rfl

namespace TransferData

variable {V : Finset (Place F)}

/-- Change of auxiliary data for adelic transfer on pure tensors: local matches for `T` at the
places of `V`, the factor relation and the comparison of stable orbital integrals give adelic
transfer for `T'`, for the same source data. -/
theorem pureAt_of_map (E : TransferData T) (E' : TransferData (T'.withSource T.sourceLevels))
    (ho : E'.ordinary = E.ordinary) (h' : E'.exceptional ⊆ V)
    (c : ∀ v, ((T'.withSource T.sourceLevels).locus v).regular → ℂ)
    (hΔ : ∀ v ∈ V, ∀ q p, (E'.factors v).Δ q p = c v q * (E.factors v).Δ (rowMap hs m v q) p)
    {f : ∀ v, (T.source v).Test} {g : ∀ v, (T.target v).Test}
    {g' : ∀ v, ((T'.withSource T.sourceLevels).target v).Test}
    (hg : ∀ v ∈ V, ∀ q, (E'.stable.atPlace v).orbital q.val (g' v) =
      c v q * (E.stable.atPlace v).orbital (rowMap hs m v q).val (g v))
    (e : ∀ v ∈ V, E.matrix.LocalMatch v (f v) (g v)) :
    IsTransferAt E' V (PlaceTests.pureAt V f) (PlaceTests.pureAt V g') := by
  refine E'.pureAt h' fun v hv => ?_
  rw [PlaceMatching.localMatch_iff]
  have hm := (PlaceMatching.localMatch_iff _ _ _ _).mp (e v hv)
  intro q
  have := match_of_map hs m v (E.factors v) (E'.factors v) (E.ordinary.atPlace v)
    (E.stable.atPlace v) (E'.stable.atPlace v) (E.classes v) (E'.classes v) (c v) (hΔ v hv)
    (hg v hv) hm q
  rw [← ho] at this
  exact this

/-- The same change of auxiliary data for the adelic transfer relation. -/
theorem pure_of_map (E : TransferData T) (E' : TransferData (T'.withSource T.sourceLevels))
    (ho : E'.ordinary = E.ordinary) (h' : E'.exceptional ⊆ V)
    (c : ∀ v, ((T'.withSource T.sourceLevels).locus v).regular → ℂ)
    (hΔ : ∀ v ∈ V, ∀ q p, (E'.factors v).Δ q p = c v q * (E.factors v).Δ (rowMap hs m v q) p)
    {f : ∀ v, (T.source v).Test} {g : ∀ v, (T.target v).Test}
    {g' : ∀ v, ((T'.withSource T.sourceLevels).target v).Test}
    (hg : ∀ v ∈ V, ∀ q, (E'.stable.atPlace v).orbital q.val (g' v) =
      c v q * (E.stable.atPlace v).orbital (rowMap hs m v q).val (g v))
    (e : ∀ v ∈ V, E.matrix.LocalMatch v (f v) (g v)) :
    IsTransfer E' (E'.ordinary.family.includeAt (E'.stage h') (PlaceTests.pureAt V f))
      (E'.stable.family.includeAt (E'.stage h') (PlaceTests.pureAt V g')) :=
  E'.includeAt h' (pureAt_of_map hs m E E' ho h' c hΔ hg e)

end TransferData
end TransferSetup
end Langlands.Endoscopy.Global
