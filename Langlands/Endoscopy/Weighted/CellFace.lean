import Langlands.Endoscopy.Weighted.ClassIntegral
import Langlands.Endoscopy.Weighted.LeviDescentActualProof
import Langlands.Endoscopy.Weighted.CentralProjection.LieFactorsProof

/-! # Extending a Levi row along an integral cocharacter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory QuotientIntegration
open MulAction ActionOrbital _root_.Topology
open Langlands.AlgebraicGeometry.PointTopology GroupScheme
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u i j k

section Extension

variable {G M V : Type*} [Group G] [Group M] {f : M →* G} {U K : Subgroup G}
  {T : Subgroup G} {S : Subgroup M}

/-- The three group properties needed to lift an arbitrary right invariant
function on the Levi quotient by Iwasawa decomposition. -/
structure LeviDecomposition (f : M →* G) (U K : Subgroup G) : Prop where
  factor : ∀ g : G, ∃ l, ∃ u ∈ U, ∃ k ∈ K, g = f l * u * k
  normalizes : ∀ l, ∀ u ∈ U, f l * u * (f l)⁻¹ ∈ U
  integral : ∀ l, ∀ u ∈ U, f l * u ∈ K → f l ∈ K

namespace LeviDecomposition

variable (A : LeviDecomposition f U K) (hT : S.map f = T) (Y : LeftQuotient S → V)
  (hY : ∀ l m, f m ∈ K → Y (Quotient.mk _ (l * m)) = Y (Quotient.mk _ l))

/-- Use the Levi factor of a representative of the ambient coset. -/
def extend (A : LeviDecomposition f U K) (_hT : S.map f = T)
    (Y : LeftQuotient S → V) (q : LeftQuotient T) : V :=
  Y (Quotient.mk _ (A.factor q.out).choose)

include A hY in
private theorem equal {l m : M} {u v a b : G} (hu : u ∈ U) (hv : v ∈ U)
    (ha : a ∈ K) (hb : b ∈ K) (he : f l * u * a = f m * v * b) :
    Y (Quotient.mk _ m) = Y (Quotient.mk _ l) := by
  let d := l⁻¹ * m
  have hd : f d ∈ K := by
    have h := A.normalizes d⁻¹ _ (U.inv_mem hu)
    rw [map_inv, inv_inv] at h
    apply A.integral d _ (U.mul_mem h hv)
    have hid : f d * ((f d)⁻¹ * u⁻¹ * f d * v) = a * b⁻¹ := by
      change f (l⁻¹ * m) * ((f (l⁻¹ * m))⁻¹ * u⁻¹ * f (l⁻¹ * m) * v) = _
      rw [map_mul, map_inv]
      calc
        _ = u⁻¹ * (f l)⁻¹ * (f m * v * b) * b⁻¹ := by group
        _ = _ := by rw [← he]; group
    rw [hid]
    exact K.mul_mem ha (K.inv_mem hb)
  simpa only [d, mul_inv_cancel_left] using hY l d hd

include hY in
theorem extend_factor (l : M) {u a : G} (hu : u ∈ U) (ha : a ∈ K) :
    A.extend hT Y (Quotient.mk _ (f l * u * a)) = Y (Quotient.mk _ l) := by
  let q : LeftQuotient T := Quotient.mk _ (f l * u * a)
  have h : QuotientGroup.rightRel T (f l * u * a) q.out := Quotient.exact (Quotient.out_eq q).symm
  rw [QuotientGroup.rightRel_apply] at h
  obtain ⟨s, hs, he⟩ := hT.ge h
  obtain ⟨v, hv, b, hb, hb'⟩ := (A.factor q.out).choose_spec
  have he' : f (s * l) * u * a = f (A.factor q.out).choose * v * b := by
    rw [map_mul, he, ← hb']
    group
  have hq : (Quotient.mk (QuotientGroup.rightRel S) (s * l)) = Quotient.mk _ l := by
    symm
    apply Quotient.sound
    change QuotientGroup.rightRel S l (s * l)
    rw [QuotientGroup.rightRel_apply, mul_inv_cancel_right]
    exact hs
  exact (A.equal Y hY hu hv ha hb he').trans (congrArg Y hq)

include hY in
theorem extend_right (g : G) (a : G) (ha : a ∈ K) :
    A.extend hT Y (Quotient.mk _ (g * a)) = A.extend hT Y (Quotient.mk _ g) := by
  obtain ⟨l, u, hu, b, hb, rfl⟩ := A.factor g
  rw [mul_assoc _ b a, A.extend_factor hT Y hY l hu (K.mul_mem hb ha),
    A.extend_factor hT Y hY l hu hb]

end LeviDecomposition

/-- A right invariant function on a left quotient is locally constant
when the right subgroup is open. -/
theorem locallyConstant_of_open_right [TopologicalSpace G] [IsTopologicalGroup G]
    (Y : LeftQuotient T → V) (hK : IsOpen (K : Set G))
    (hY : ∀ g, ∀ a ∈ K, Y (Quotient.mk _ (g * a)) = Y (Quotient.mk _ g)) :
    IsLocallyConstant Y := by
  intro A
  apply (leftQuotient_isOpenQuotientMap T).isQuotientMap.isOpen_preimage.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro g hg
  refine ⟨(fun a => g * a) '' (K : Set G), ?_, (Homeomorph.mulLeft g).isOpenMap _ hK,
    ⟨1, K.one_mem, mul_one _⟩⟩
  rintro _ ⟨a, ha, rfl⟩
  change Y (Quotient.mk _ (g * a)) ∈ A
  rw [hY g a ha]
  exact hg

theorem measurable_unit_orbit [TopologicalSpace G] [IsTopologicalGroup G]
    {X : Type*} [MulAction G X] (x : X)
    [MeasurableSpace (LeftQuotient (stabilizer G x))]
    [BorelSpace (LeftQuotient (stabilizer G x))]
    (lat : Set X) (hK : IsOpen (K : Set G))
    (hs : ∀ g ∈ K, ∀ z : X, g • z ∈ lat ↔ z ∈ lat) :
    Measurable (orbitFunction G x (unitTest lat)) := by
  refine (locallyConstant_of_open_right _ hK ?_).continuous.measurable
  intro g a ha
  change unitTest lat ((g * a)⁻¹ • x) = unitTest lat (g⁻¹ • x)
  rw [mul_inv_rev, mul_smul]
  by_cases h : g⁻¹ • x ∈ lat
  · simp [unitTest, h, (hs a⁻¹ (K.inv_mem ha) _).mpr h]
  · simp [unitTest, h, mt (hs a⁻¹ (K.inv_mem ha) _).mp h]

theorem measurable_quotient_weight [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
    {I : Type*} [Finite I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (dv : Measure V)
    [dv.IsAddHaarMeasure] (Y : LeftQuotient T → I → V) (hK : IsOpen (K : Set G))
    (hY : ∀ g, ∀ a ∈ K, Y (Quotient.mk _ (g * a)) = Y (Quotient.mk _ g)) :
    Measurable (fun q => arthurWeight dv (Y q)) := by
  exact (locallyConstant_of_open_right _ hK fun g a ha =>
    congrArg (arthurWeight dv) (hY g a ha)).continuous.measurable

end Extension

namespace RationalLie

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (M : IntegralModel ↥𝒪[F] F G)
  (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
  [IsAffine (M.cellLevi χ).X.left] [IsAffineHom (M.cellLevi χ).X.hom]
  [LocallyOfFiniteType (M.cellLevi χ).X.hom]

open LeviIwasawaProof in
omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffine (M.cellLevi χ).X.left]
    [IsAffineHom (M.cellLevi χ).X.hom] [LocallyOfFiniteType (M.cellLevi χ).X.hom] in
theorem cellDecomposition (hG : IsConnectedReductive G)
    (hs : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group)) :
    LeviDecomposition (rationalPoints.map (M.cellLeviHom χ))
      (IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ)))
      M.integralPoints where
  factor := levi_unipotent_integral_factor M χ hG hs
  normalizes := cellLeviHom_conj_mem_unipotent M χ
  integral l _ hu h := (levi_unipotent_integral hG M hs χ l hu h).1

/-- A row on the Levi of the generic cocharacter, with the integral
subgroup and lattice pulled back from the ambient model. -/
structure CellRow where
  dl : Measure (rationalPoints (M.cellLevi χ))
  [haar : dl.IsHaarMeasure]
  mass : dl (rationalPoints.map (M.cellLeviHom χ) ⁻¹' M.integralPoints) = 1
  C : Type k
  [finite : Finite C]
  point : C → Space (M.cellLevi χ)
  closed : ∀ c, IsClosed (stabilizer (rationalPoints (M.cellLevi χ)) (point c) :
    Set (rationalPoints (M.cellLevi χ)))
  I : Type i
  [fin : Finite I]
  V : Type j
  [norm : NormedAddCommGroup V]
  [real : NormedSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
  [meas : MeasurableSpace V]
  [borel : BorelSpace V]
  dv : Measure V
  [haarV : dv.IsAddHaarMeasure]
  Y : ∀ c, LeftQuotient (stabilizer (rationalPoints (M.cellLevi χ)) (point c)) → I → V
  right : ∀ c l m, rationalPoints.map (M.cellLeviHom χ) m ∈ M.integralPoints →
    ∀ p, Y c (Quotient.mk _ (l * m)) p = Y c (Quotient.mk _ l) p

attribute [instance] CellRow.haar CellRow.finite CellRow.fin CellRow.norm CellRow.real
  CellRow.fd CellRow.meas CellRow.borel CellRow.haarV

namespace CellRow

variable {M χ} (B : CellRow.{u,i,j,k} M χ)

/-- The ambient Lie element attached to an index of the Levi row. -/
def image (c : B.C) : Space G := Lie.targetMapLieHom (M.cellLeviHom χ) F (B.point c)

abbrev S (c : B.C) := stabilizer (rationalPoints (M.cellLevi χ)) (B.point c)
abbrev T (c : B.C) := stabilizer (rationalPoints G) (B.image c)

def row : LieSumData.{u,u,u,i,j,k} F where
  L := Space (M.cellLevi χ)
  G := rationalPoints (M.cellLevi χ)
  compact := rationalPoint_locallyCompactSpace F (M.cellLevi χ)
  dg := B.dl
  C := B.C
  point := B.point
  closed := B.closed
  U := Lie.targetMapLieHom (M.cellLeviHom χ) F ⁻¹' lattice M
  I := B.I
  V := B.V
  «μ» := B.dv
  Y := B.Y

variable (c : B.C) (hG : IsConnectedReductive G)
  (hs : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group))
  (hT : (B.S c).map (rationalPoints.map (M.cellLeviHom χ)) = B.T c)

def vertices (hG : IsConnectedReductive G)
    (hs : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group))
    (hT : (B.S c).map (rationalPoints.map (M.cellLeviHom χ)) = B.T c) :
    LeftQuotient (B.T c) → B.I → B.V :=
  (cellDecomposition M χ hG hs).extend hT (B.Y c)

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType (M.cellLevi χ).X.hom] in
theorem vertices_factor (l : rationalPoints (M.cellLevi χ))
    (t : IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ)))
    (a : M.integralPoints) :
    B.vertices c hG hs hT (Quotient.mk _ (rationalPoints.map (M.cellLeviHom χ) l *
      ((t : rationalPoints G) * a))) = B.Y c (Quotient.mk _ l) := by
  rw [← mul_assoc]
  exact (cellDecomposition M χ hG hs).extend_factor hT (B.Y c)
    (fun l m hm => funext (B.right c l m hm)) l t.property a.property

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType (M.cellLevi χ).X.hom] in
theorem vertices_right (g : rationalPoints G) (a : rationalPoints G) (ha : a ∈ M.integralPoints) :
    B.vertices c hG hs hT (Quotient.mk _ (g * a)) = B.vertices c hG hs hT (Quotient.mk _ g) :=
  (cellDecomposition M χ hG hs).extend_right hT (B.Y c)
    (fun l m hm => funext (B.right c l m hm)) g a ha

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom (M.cellLevi χ).X.hom] [LocallyOfFiniteType (M.cellLevi χ).X.hom] in
theorem open_level :
    IsOpen (M.integralPoints.comap (rationalPoints.map (M.cellLeviHom χ)) :
      Set (rationalPoints (M.cellLevi χ))) := by
  have h : Continuous (rationalPoints.map (M.cellLeviHom χ)) :=
    continuous_rationalPointMap F (M.cellLeviHom χ).hom.hom
  exact M.isOpen_integralPoints_localField.preimage h

theorem measurable :
    Measurable (fun q => arthurWeight B.dv (B.vertices c hG hs hT q)) ∧
    Measurable (fun q => arthurWeight B.dv (B.Y c q)) ∧
    Measurable (orbitFunction (rationalPoints G) (B.image c) (unitTest (lattice M))) ∧
    Measurable (orbitFunction (rationalPoints (M.cellLevi χ)) (B.point c)
      (unitTest (Lie.targetMapLieHom (M.cellLeviHom χ) F ⁻¹' lattice M))) := by
  have hK := M.isOpen_integralPoints_localField
  refine ⟨measurable_quotient_weight _ _ hK (B.vertices_right c hG hs hT),
    measurable_quotient_weight _ _ (open_level (M := M) (χ := χ))
      (fun l m hm => funext (B.right c l m hm)),
    measurable_unit_orbit _ _ hK (fun _ => smul_mem_lattice M),
    measurable_unit_orbit _ _ (open_level (M := M) (χ := χ)) ?_⟩
  intro l hl x
  rw [Set.mem_preimage, Set.mem_preimage, ← LeviDescentActual.smul_targetMapLieHom]
  exact smul_mem_lattice M (g := rationalPoints.map (M.cellLeviHom χ) l) hl _

omit [LocallyOfFiniteType (M.cellLevi χ).X.hom] in
theorem integrable [ContinuousSMul (rationalPoints G) (Space G)]
    (hc : IsClosed (orbit (rationalPoints G) (B.image c))) (ν : Measure (LeftQuotient (B.T c)))
    [IsLocallyFiniteMeasure ν] :
    Integrable (arthurIntegrand B.dv (B.vertices c hG hs hT)
      (orbitFunction (rationalPoints G) (B.image c) (unitTest (lattice M)))) ν := by
  have hm := M.isSmooth_of_reductive_localField hG hs
  obtain ⟨hlc, hlo⟩ := UnipotentHaar.isCompact_isOpen_lattice M hm
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  obtain ⟨d, b, _⟩ := UnipotentHaar.exists_basis_lattice M hm
  let e : Space G ≃ₜ (Fin d → F) :=
    { b.equivFun.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap }
  have : T2Space (Space G) := e.isEmbedding.t2Space
  have : LocallyCompactSpace (Space G) := e.isOpenEmbedding.locallyCompactSpace
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have : SecondCountableTopology (rationalPoints G) := rationalPoint_secondCountableTopology F G
  exact CentralProjection.lieFactors.{u,u,u,i,j}.2 _ _ hc ν B.dv (B.vertices c hG hs hT)
    ⟨M.integralPoints, M.isOpen_integralPoints_localField⟩ (B.vertices_right c hG hs hT)
    (lattice M) hlo hlc

/-- Regularity, centralizer and measure inputs at one index. The covering
quotient has the given measure and its stabilizer measure is transported
from the Levi row. -/
structure Comparison (m : B.row.Measures) (ν : Measure (LeftQuotient (B.T c))) where
  group : IsConnectedReductive G
  special : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group)
  regular : lieDiscriminant F (B.image c) ≠ 0
  centralizer : ∀ z : Space G, ⁅B.image c, z⁆ = 0 →
    z ∈ LinearMap.range (Lie.targetMapLieHom (M.cellLeviHom χ) F :
      Space (M.cellLevi χ) →ₗ[F] Space G)
  closed : IsClosed (B.T c : Set (rationalPoints G))
  stabilizer_eq : (B.S c).map (rationalPoints.map (M.cellLeviHom χ)) = B.T c
  dg : Measure (rationalPoints G)
  [haar : dg.IsHaarMeasure]
  mass : dg (M.integralPoints : Set (rationalPoints G)) = 1
  dh : Measure (B.T c)
  [subgroup : dh.IsHaarMeasure]
  [right : dh.IsMulRightInvariant]
  push : dh = (m.dt c).map (fun h =>
    ⟨rationalPoints.map (M.cellLeviHom χ) h.val, stabilizer_eq.le ⟨h.val, h.2, rfl⟩⟩)
  compatible : IsCompatible (B.T c) dg dh ν

attribute [instance] Comparison.haar Comparison.subgroup Comparison.right

namespace Comparison

variable {B c} {m : B.row.Measures} {ν : Measure (LeftQuotient (B.T c))}
  (A : B.Comparison c m ν)

def Z := B.vertices c A.group A.special A.stabilizer_eq

/-- The actual normalized integral, evaluated without a choice of
factorization in the conclusion. -/
theorem term [CharZero F] :
    weightedLieIntegral F (rationalPoints G) (B.image c) ν B.dv A.Z (unitTest (lattice M)) =
      B.row.term m c := by
  obtain ⟨hw, hwL, ht, htL⟩ := B.measurable c A.group A.special A.stabilizer_eq
  exact @leviDescentActual.{u,i,j,i,j} F _ _ _ _ _ G _ _ _ A.group M A.special χ _ _ _
    (B.point c) A.regular A.centralizer A.closed A.stabilizer_eq A.dg A.haar B.dl B.haar
    A.mass B.mass A.dh A.subgroup A.right (m.dt c) (m.haar c) (m.right c) A.push
    (TwistedSpace.quotientMeasurableSpace (B.T c)) (TwistedSpace.quotientBorelSpace (B.T c))
    (B.row.quot c) (B.row.borelQ c) ν (m.ν c) A.compatible
    (m.compatible c) B.I _ B.V _ _ _ _ _ B.dv B.haarV B.I _ B.V _ _ _ _ _ B.dv B.haarV
    A.Z (B.Y c)
    (fun l t a => congrArg (arthurWeight B.dv)
      (B.vertices_factor c A.group A.special A.stabilizer_eq l t a)) hw hwL ht htL

end Comparison

end CellRow

attribute [local instance] LeviDescentActual.unipotentScheme_isAffineHom

/-- Construction of the parabolic data for a face, with the prescribed
differential, unipotent radical and integral subgroup. -/
def CellFaceStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (M : IntegralModel ↥𝒪[F] F G)
    (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
    [IsAffine (M.cellLevi χ).X.left] [IsAffineHom (M.cellLevi χ).X.hom]
    [LocallyOfFiniteType (M.cellLevi χ).X.hom] (B : CellRow.{u,i,j,k} M χ)
    (c : B.C) (m : B.row.Measures) (ν : Measure (LeftQuotient (B.T c)))
    (A : B.Comparison c m ν),
    ∃ D : B.row.FaceData m c (B.image c) ν (lattice M) A.Z,
      D.e = Lie.targetMapLieHom (M.cellLeviHom χ) F ∧
      D.f = rationalPoints.map (M.cellLeviHom χ) ∧
      D.U = IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ)) ∧
      D.K = M.integralPoints ∧ D.n = unipotentLie M χ

end RationalLie
end Langlands.Endoscopy.Weighted
