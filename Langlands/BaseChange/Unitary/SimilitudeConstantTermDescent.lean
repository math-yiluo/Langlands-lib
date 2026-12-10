import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries
import Langlands.BaseChange.LeviNormDescent
import Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma

/-! # Normalized constant terms and regular descent for unitary similitudes -/

noncomputable section

set_option autoImplicit false

open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.Shimura Langlands.TraceFormula MeasureTheory Topology
open scoped NNReal

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

private abbrev componentUnits : C.G →* ∀ w : C.unitary.W, GeneralLinear n (C.unitary.B w) :=
  MulEquiv.piUnits.toMonoidHom.comp C.matrixUnit

/-- The standard parabolic is upper block triangular in each coefficient field. -/
def standardParabolic (P : StandardLeviShape C.unitary) : Subgroup C.G :=
  (Subgroup.pi Set.univ (fun w => (P.blocks w).parabolic (C.unitary.B w))).comap C.componentUnits

/-- The unipotent radical of the standard parabolic, included in the similitude group. -/
def parabolicRadical (P : StandardLeviShape C.unitary) : Subgroup C.G :=
  (Subgroup.pi Set.univ (fun w => (P.blocks w).unipotentSubgroup (C.unitary.B w))).comap
    C.componentUnits

/-- The unipotent radical of the standard Borel in the Levi, included in the ambient group. -/
def leviBorelRadical (P : StandardLeviShape C.unitary) : Subgroup C.G :=
  C.N ⊓ C.standardLevi P

theorem mem_standardLevi_iff_offBlock_eq_zero (P : StandardLeviShape C.unitary) (g : C.G) :
    g ∈ C.standardLevi P ↔ ∀ (w : C.unitary.W) (i j : Fin n),
      (P.blocks w).coordinateBlock i ≠ (P.blocks w).coordinateBlock j →
        (C.matrixUnit g).val w i j = 0 := by
  rw [C.mem_standardLevi_iff]
  refine forall_congr' fun w => ?_
  let B := P.blocks w
  rw [mem_leviSubgroup_iff_offBlock_eq_zero]
  constructor
  · intro h i j hij
    obtain ⟨⟨k, a⟩, rfl⟩ := B.indexEquiv.surjective i
    obtain ⟨⟨l, b⟩, rfl⟩ := B.indexEquiv.surjective j
    change (C.matrixUnit g).val w (B.index k a) (B.index l b) = 0
    apply h k l a b
    simpa only [GeneralLinear.BlockShape.coordinateBlock, B, Equiv.symm_apply_apply] using hij
  · intro h k l a b hkl
    apply h (B.index k a) (B.index l b)
    change B.coordinateBlock (B.indexEquiv ⟨k, a⟩) ≠ B.coordinateBlock (B.indexEquiv ⟨l, b⟩)
    simpa only [GeneralLinear.BlockShape.coordinateBlock, Equiv.symm_apply_apply] using hkl

private theorem parabolicRadical_mem_normalizer (P : StandardLeviShape C.unitary)
    (m : C.standardLevi P) : m.val ∈ Subgroup.normalizer (C.parabolicRadical P) := by
  apply Subgroup.le_normalizer_comap C.componentUnits
  refine Subgroup.mem_normalizer_iff.2 fun g => ?_
  simp only [Subgroup.mem_pi, Set.mem_univ, true_implies]
  refine forall_congr' fun w => ?_
  exact (Subgroup.mem_normalizer_iff.1
    ((P.blocks w).leviSubgroup_le_normalizer_unipotentSubgroup (C.unitary.B w)
      ((C.mem_standardLevi_iff P m.val).1 m.property w))) (g w)

private theorem torus_mem_normalizer_leviBorelRadical (P : StandardLeviShape C.unitary) (t : C.T) :
    t.val ∈ Subgroup.normalizer (C.leviBorelRadical P) := by
  let B := GeneralLinear.BlockShape.singletons n
  apply Subgroup.inf_normalizer_le_normalizer_inf
  refine ⟨?_, (C.standardLevi P).le_normalizer (C.torus_le_standardLevi P t.property)⟩
  change t.val ∈ Subgroup.normalizer ((GeneralLinear.upperUnipotent n C.M).comap C.linearMatrix)
  rw [← GeneralLinear.BlockShape.singletons_unipotentSubgroup]
  apply Subgroup.le_normalizer_comap C.linearMatrix
  exact B.leviSubgroup_le_normalizer_unipotentSubgroup C.M t.property

private theorem continuous_componentUnits : Continuous C.componentUnits :=
  ContinuousMulEquiv.piUnits.continuous.comp C.continuous_matrixUnit

/-- The parabolic radical is closed in the similitude group. -/
theorem isClosed_parabolicRadical (P : StandardLeviShape C.unitary) :
    IsClosed (C.parabolicRadical P : Set C.G) :=
  (isClosed_set_pi fun w _ => (P.blocks w).isClosed_unipotentSubgroup (C.unitary.B w)).preimage
    C.continuous_componentUnits

private theorem isClosed_leviBorelRadical (P : StandardLeviShape C.unitary) :
    IsClosed (C.leviBorelRadical P : Set C.G) :=
  (GeneralLinear.UpperUnipotent.isClosed.preimage C.continuous_linearMatrix).inter
    (C.isClosed_standardLevi P)

private def conjugationOnSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (g : Subgroup.normalizer (H : Set G)) : H ≃ₜ* H := by
  let c : H ≃* H :=
    { toFun := fun x => ⟨g.val * x.val * g.val⁻¹,
        (Subgroup.mem_normalizer_iff.1 g.property x.val).1 x.property⟩
      invFun := fun x => ⟨g.val⁻¹ * x.val * g.val,
        (Subgroup.mem_normalizer_iff''.1 g.property x.val).1 x.property⟩
      left_inv := fun x => Subtype.ext (show g.val⁻¹ * (g.val * x.val * g.val⁻¹) * g.val = _ by group)
      right_inv := fun x => Subtype.ext (show g.val * (g.val⁻¹ * x.val * g.val) * g.val⁻¹ = _ by group)
      map_mul' := fun x y => Subtype.ext (show
        g.val * (x.val * y.val) * g.val⁻¹ =
          (g.val * x.val * g.val⁻¹) * (g.val * y.val * g.val⁻¹) by group) }
  refine ⟨c, ?_, ?_⟩
  · exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  · exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

private def subgroupLevel (H : Subgroup C.G) (hH : IsClosed (H : Set C.G)) :
    CompactOpenLevel H where
  openSubgroup := C.K.openSubgroup.comap H.subtype continuous_subtype_val
  isCompact := (show IsClosedEmbedding (Subtype.val : H → C.G) from
    ⟨IsEmbedding.subtypeVal, by simpa using hH⟩).isCompact_preimage C.K.isCompact

open TopologicalSpace in
private def volumeOneHaar {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (K : CompactOpenLevel G) :
    Measure G :=
  Measure.haarMeasure
    { carrier := K.subgroup
      isCompact' := K.isCompact
      interior_nonempty' := by
        change (interior (K.openSubgroup : Set G)).Nonempty
        rw [K.openSubgroup.isOpen.interior_eq]
        exact ⟨1, K.subgroup.one_mem⟩ }

/-- The hyperspecial level on the standard Levi is its intersection with the ambient level. -/
def leviLevel (P : StandardLeviShape C.unitary) : CompactOpenLevel (C.standardLevi P) :=
  C.subgroupLevel _ (C.isClosed_standardLevi P)

/-- The standard Levi Haar measure gives its hyperspecial subgroup volume one. -/
def leviHaar (P : StandardLeviShape C.unitary) : Measure (C.standardLevi P) :=
  let : LocallyCompactSpace (C.standardLevi P) := (C.isClosed_standardLevi P).locallyCompactSpace
  volumeOneHaar (C.leviLevel P)

/-- The parabolic radical Haar measure gives its hyperspecial intersection volume one. -/
def parabolicRadicalHaar (P : StandardLeviShape C.unitary) : Measure (C.parabolicRadical P) :=
  let hU := C.isClosed_parabolicRadical P
  let : LocallyCompactSpace (C.parabolicRadical P) := hU.locallyCompactSpace
  volumeOneHaar (C.subgroupLevel _ hU)

/-- The parabolic modulus is the factor by which conjugation scales volumes on its radical. -/
def parabolicModulus (P : StandardLeviShape C.unitary) (m : C.standardLevi P) : ℝ≥0 :=
  let : LocallyCompactSpace (C.parabolicRadical P) := (C.isClosed_parabolicRadical P).locallyCompactSpace
  mulEquivHaarChar (conjugationOnSubgroup (C.parabolicRadical P)
    ⟨m.val, C.parabolicRadical_mem_normalizer P m⟩)

/-- The normalized parabolic constant term with compact average `f(k⁻¹ m u θ(k))`.
The identity twist gives the ordinary constant term. -/
def normalizedConstantTerm (P : StandardLeviShape C.unitary) (θ : C.G →* C.G)
    (f : C.G → ℂ) (m : C.standardLevi P) : ℂ :=
  (Real.sqrt (C.parabolicModulus P m) : ℝ) *
    ∫ u : C.parabolicRadical P, (∫ k in (C.K.subgroup : Set C.G),
      f (k⁻¹ * m.val * u.val * θ k) ∂C.normalizedHaar) ∂C.parabolicRadicalHaar P

private def leviBorelRadicalHaar (P : StandardLeviShape C.unitary) : Measure (C.leviBorelRadical P) :=
  let hU := C.isClosed_leviBorelRadical P
  let : LocallyCompactSpace (C.leviBorelRadical P) := hU.locallyCompactSpace
  volumeOneHaar (C.subgroupLevel _ hU)

private def leviBorelModulus (P : StandardLeviShape C.unitary) (t : C.T) : ℝ≥0 :=
  let : LocallyCompactSpace (C.leviBorelRadical P) := (C.isClosed_leviBorelRadical P).locallyCompactSpace
  mulEquivHaarChar (conjugationOnSubgroup (C.leviBorelRadical P)
    ⟨t.val, C.torus_mem_normalizer_leviBorelRadical P t⟩)

/-- The Levi Satake transform uses the ambient diagonal torus and the Levi Borel's radical. -/
def leviSatakeTransform (P : StandardLeviShape C.unitary) (f : SchwartzBruhat (C.standardLevi P))
    (χ : C.T →* ℂˣ) : ℂ :=
  ∫ t : C.T, (∫ u : C.leviBorelRadical P,
      f ⟨t.val * u.val, (C.standardLevi P).mul_mem
        (C.torus_le_standardLevi P t.property) u.property.2⟩ ∂C.leviBorelRadicalHaar P) *
    (χ t : ℂ) * (Real.sqrt (C.leviBorelModulus P t) : ℝ) ∂C.torusHaar

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

private theorem componentSource_bar (k : D.upper.unitary.W) :
    D.componentSource (D.upper.unitary.bar k) = D.base.unitary.bar (D.componentSource k) := by
  classical
  by_contra hne
  let e : D.base.M := fun j => if j = D.componentSource (D.upper.unitary.bar k) then 1 else 0
  have he := congrFun (D.coefficientExtend_conj e) k
  rw [D.coefficientExtend_apply] at he
  change D.componentExtend k (D.base.unitary.c _ (e (D.base.unitary.bar (D.componentSource k)))) =
    D.upper.unitary.c k (D.coefficientExtend e (D.upper.unitary.bar k)) at he
  rw [D.coefficientExtend_apply] at he
  simp [e, Ne.symm hne] at he

/-- The block shape after extending coefficients along `L/F`. -/
def upperLeviShape (P : StandardLeviShape D.base.unitary) : StandardLeviShape D.upper.unitary where
  blocks w := P.blocks (D.componentSource w)
  reverseBlocks w := (congrArg P.blocks (D.componentSource_bar w)).trans
    (P.reverseBlocks (D.componentSource w))

private theorem coefficientAction_eq_zero (x : D.upper.M) (w : D.upper.unitary.W)
    (hx : ∀ k, D.componentSource k = D.componentSource w → x k = 0) :
    D.coefficientAction x w = 0 := by
  classical
  let e : D.base.M := fun j => if j = D.componentSource w then 1 else 0
  have hprod : D.coefficientExtend e * x = 0 := by
    funext k
    change D.coefficientExtend e k * x k = 0
    rw [D.coefficientExtend_apply]
    by_cases h : D.componentSource k = D.componentSource w
    · rw [hx k h, mul_zero]
    · simp [e, h]
  have he := congrFun (congrArg D.coefficientAction hprod) w
  rw [map_mul, map_zero, D.coefficientAction_extend] at he
  change D.coefficientExtend e w * D.coefficientAction x w = 0 at he
  simpa [D.coefficientExtend_apply, e] using he

variable [NeZero n]

private theorem action_mem_upperLevi (P : StandardLeviShape D.base.unitary)
    {g : D.upper.G} (hg : g ∈ D.upper.standardLevi (D.upperLeviShape P)) :
    D.action g ∈ D.upper.standardLevi (D.upperLeviShape P) := by
  rw [D.upper.mem_standardLevi_iff_offBlock_eq_zero] at hg ⊢
  intro w i j hij
  rw [D.action_matrixUnit]
  change D.coefficientAction (fun k => (D.upper.matrixUnit g).val k i j) w = 0
  apply D.coefficientAction_eq_zero _ w
  intro k hk
  apply hg k i j
  change (P.blocks (D.componentSource k)).coordinateBlock i ≠
    (P.blocks (D.componentSource k)).coordinateBlock j
  rw [hk]
  exact hij

/-- The upper cyclic generator restricted to the scalar-extended Levi. -/
def leviAction (P : StandardLeviShape D.base.unitary) :
    D.upper.standardLevi (D.upperLeviShape P) →* D.upper.standardLevi (D.upperLeviShape P) :=
  (D.action.toMonoidHom.comp (D.upper.standardLevi (D.upperLeviShape P)).subtype).codRestrict _
    (fun g => D.action_mem_upperLevi P g.property)

/-- A norm in the Levi aligns the two norm matrices by an ambient block-diagonal frame. -/
def IsLeviNormOf (P : StandardLeviShape D.base.unitary) (γ : D.base.standardLevi P)
    (δ : D.upper.standardLevi (D.upperLeviShape P)) : Prop :=
  D.base.multiplier γ.val = D.scalarNorm (D.upper.multiplier δ.val) ∧
    ∃ h : D.upper.H, (∀ w : D.upper.unitary.W,
      MulEquiv.piUnits h w ∈ ((D.upperLeviShape P).blocks w).leviSubgroup (D.upper.unitary.B w)) ∧
      MulAut.conj h (D.upper.matrixUnit (D.baseChange γ.val)) = D.upper.matrixUnit (D.norm δ.val)

end UnramifiedSimilitudeDatum

namespace SimilitudeModel

variable {F : Type r} [Field F] [TopologicalSpace F] {n : ℕ} (C : SimilitudeModel.{u, v} F n)

private theorem scalarMatrix_smul_entry (s : F) (A : C.unitary.R) (w : C.unitary.W)
    (i j : Fin n) : (s • A) w i j = C.scalar s w * A w i j := by
  have hs : C.scalarMatrix s w = Matrix.diagonal (fun _ : Fin n => C.scalar s w) := by
    ext i j
    rw [C.scalarMatrix_apply, Matrix.diagonal_apply]
  change (C.scalarMatrix s w * A w) i j = _
  rw [hs, Matrix.diagonal_mul]

private def offBlockEntries (P : StandardLeviShape C.unitary) (X : C.unitary.R) : C.unitary.R :=
  fun w i j => if (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j
    then 0 else X w i j

/-- Projection onto the entries outside the diagonal blocks. -/
def offBlockProjection (P : StandardLeviShape C.unitary) :
    C.unitary.R →ₗ[F] C.unitary.R where
  toFun := C.offBlockEntries P
  map_add' X Y := by
    funext w i j
    change C.offBlockEntries P (X + Y) w i j =
      C.offBlockEntries P X w i j + C.offBlockEntries P Y w i j
    by_cases h : (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j
    · simp only [offBlockEntries, h, ite_true, add_zero]
    · simp only [offBlockEntries, h, ite_false]
      rfl
  map_smul' s X := by
    funext w i j
    change C.offBlockEntries P (s • X) w i j = (s • C.offBlockEntries P X) w i j
    rw [C.scalarMatrix_smul_entry]
    by_cases h : (P.blocks w).coordinateBlock i = (P.blocks w).coordinateBlock j
    · simp only [offBlockEntries, h, ite_true, mul_zero]
    · simp only [offBlockEntries, h, ite_false, C.scalarMatrix_smul_entry]

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

/-- `|D_{G/M}(γ)|_F` computed on the full algebra of matrices over the quadratic
coefficients. The operator fixes the diagonal-block subspace and acts by
`1 - Ad(γ⁻¹)` on the off-block subspace. The determinant over `F` on the latter
is the square of the relative Lie-algebra determinant. -/
def relativeDiscriminantAbs (P : StandardLeviShape C.unitary) (γ : C.standardLevi P) : ℝ :=
  let g := C.matrixUnit γ.val
  let operator := LinearMap.id -
    (LinearMap.mulLeftRight F ((g⁻¹).val, g.val)).comp (C.offBlockProjection P)
  Real.sqrt ((LocalFieldData.ofInstances F).normalizedAbs (LinearMap.det operator))

end SimilitudeModel

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

/-- The orbital descent equality with both Haar measures on the same centralizer.
The images of the centralizer measures in the ambient group agree. The quotient
measures are compatible with the supplied ambient and Levi Haar measures. -/
def HasRegularOrbitalDescent {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (M : Subgroup G) (θG : G →* G) (θM : M →* M)
    (x : M) (μG : Measure G) (μM : Measure M) (disc : ℝ) (f : G → ℂ) (fM : M → ℂ) : Prop :=
  let xG : ({x.val} : Set G) := ⟨x.val, rfl⟩
  let xM : ({x} : Set M) := ⟨x, rfl⟩
  (twistedCentralizer θM x).map M.subtype = twistedCentralizer θG x.val ∧
    0 < disc ∧
    ∀ (oG : RegularOrbitalMeasures θG μG {x.val}) (oM : RegularOrbitalMeasures θM μM {x}),
      (oM.centralizer xM).map (fun z => z.val.val) =
        (oG.centralizer xG).map Subtype.val →
      Integrable (twistedOrbitFunction θG x.val f) (oG.quotient xG) ∧
      Integrable (twistedOrbitFunction θM x fM) (oM.quotient xM) ∧
      twistedOrbitalIntegral θG x.val (oG.quotient xG) f =
        ((Real.sqrt disc)⁻¹ : ℝ) * twistedOrbitalIntegral θM x (oM.quotient xM) fM

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

/-- The ordinary orbital integral of an ambient-regular element of a standard Levi
descends to the normalized constant term with the inverse square root of the
relative discriminant. -/
def UnramifiedSimilitudeConstantTermDescent : Prop :=
  ∀ (P : StandardLeviShape D.base.unitary) (γ : D.base.standardLevi P)
    (f : SchwartzBruhat D.base.G), D.base.IsRegularSemisimple γ.val →
    ∃ fP : SchwartzBruhat (D.base.standardLevi P),
      (fP : D.base.standardLevi P → ℂ) =
        D.base.normalizedConstantTerm P (MonoidHom.id D.base.G) f ∧
      HasRegularOrbitalDescent (D.base.standardLevi P) (MonoidHom.id D.base.G)
        (MonoidHom.id (D.base.standardLevi P)) γ D.base.normalizedHaar (D.base.leviHaar P)
        (D.base.relativeDiscriminantAbs P γ) f fP

/-- The twisted orbital integral descends to the normalized twisted constant term.
The relative discriminant is evaluated at the base norm in the Levi. -/
def UnramifiedSimilitudeTwistedConstantTermDescent : Prop :=
  ∀ (P : StandardLeviShape D.base.unitary) (γ : D.base.standardLevi P)
    (δ : D.upper.standardLevi (D.upperLeviShape P)) (φ : SchwartzBruhat D.upper.G),
    D.base.IsRegularSemisimple γ.val → D.IsLeviNormOf P γ δ →
    let PL := D.upperLeviShape P
    ∃ φP : SchwartzBruhat (D.upper.standardLevi PL),
      (φP : D.upper.standardLevi PL → ℂ) = D.upper.normalizedConstantTerm PL D.action.toMonoidHom φ ∧
      HasRegularOrbitalDescent (D.upper.standardLevi PL) D.action.toMonoidHom (D.leviAction P)
        δ D.upper.normalizedHaar (D.upper.leviHaar PL) (D.base.relativeDiscriminantAbs P γ) φ φP

/-- The Satake norm-pair condition on the two corresponding standard Levis. -/
def IsLeviNormPair (P : StandardLeviShape D.base.unitary)
    (fP : SchwartzBruhat (D.base.standardLevi P))
    (φP : SchwartzBruhat (D.upper.standardLevi (D.upperLeviShape P))) : Prop :=
  let PL := D.upperLeviShape P
  let KF := (D.base.leviLevel P).subgroup
  let KL := (D.upper.leviLevel PL).subgroup
  fP ∈ Hecke.TestFunction.biInvariant KF KF ∧
    φP ∈ Hecke.TestFunction.biInvariant KL KL ∧
    ∀ χ : D.base.UnramifiedCharacter,
      D.base.leviSatakeTransform P fP χ.val =
        D.upper.leviSatakeTransform PL φP (χ.val.comp D.torusNorm)

/-- Normalized constant terms of a spherical norm pair are a spherical norm pair
on the corresponding Levis, with the same torus norm. -/
def UnramifiedSimilitudeNormPairConstantTerm : Prop :=
  ∀ (P : StandardLeviShape D.base.unitary)
    (f : SchwartzBruhat D.base.G) (φ : SchwartzBruhat D.upper.G),
    IsNormPair D f φ →
    let PL := D.upperLeviShape P
    ∃ (fP : SchwartzBruhat (D.base.standardLevi P))
      (φP : SchwartzBruhat (D.upper.standardLevi PL)),
      (fP : D.base.standardLevi P → ℂ) =
        D.base.normalizedConstantTerm P (MonoidHom.id D.base.G) f ∧
      (φP : D.upper.standardLevi PL → ℂ) = D.upper.normalizedConstantTerm PL D.action.toMonoidHom φ ∧
      IsLeviNormPair D P fP φP

end Langlands.BaseChange.Unitary
