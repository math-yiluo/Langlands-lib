import Langlands.Endoscopy.Weighted.FacetChartDirection
import Langlands.Endoscopy.Weighted.FacetSplitTorusFactor
import Langlands.GroupScheme.Rational.RelativeRootSignInclusionsProof
import Langlands.GroupScheme.Rational.CentralizerRootSupport
import Langlands.GroupScheme.Rational.RationalCocharacterParabolicModels
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.GroupScheme.Dynamic.ConnectedProof

/-! # Signs of roots and dynamic subgroups of cocharacters in a chart apartment -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GeometricLie
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

universe u i x y r

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P}

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "torBC" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))

local instance baseChange_affine {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] : IsAffineHom ((BC).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- The cocharacter of the base-changed multiplicative group given by a homomorphism into the
chart torus. -/
private abbrev factorCocharacter
    (f : (BC).obj (GmF).toGrp ⟶ C.p.toSplitPinning.torus.toGrp) :
    cocharacterLattice C.p.toSplitPinning.torus :=
  cocharacterLattice.baseChange (algebraBaseMap F K) GmF (𝟙 GmF) ≫
    (Additive.ofMul f : (torBC).obj GmF ⟶ C.p.toSplitPinning.torus)

private theorem baseChangeCocharacter_factor {ψ : (GmF).toGrp ⟶ C.G}
    {f : (BC).obj (GmF).toGrp ⟶ C.p.toSplitPinning.torus.toGrp}
    (hf : f ≫ C.torusIncl = (BC).map ψ) :
    Dynamic.baseChangeCocharacter (algebraBaseMap F K) ψ =
      CommGroupScheme.groupHom (factorCocharacter (C := C) f) ≫ C.torusIncl := by
  have e : CommGroupScheme.groupHom (factorCocharacter (C := C) f) =
      Dynamic.baseChangeCocharacter (algebraBaseMap F K) (𝟙 (GmF).toGrp) ≫ f := rfl
  rw [e, Category.assoc, hf, Dynamic.baseChangeCocharacter, Dynamic.baseChangeCocharacter,
    CategoryTheory.Functor.map_id, Category.comp_id]

private theorem point_factor {ψ : (GmF).toGrp ⟶ C.G}
    {f : (BC).obj (GmF).toGrp ⟶ C.p.toSplitPinning.torus.toGrp}
    (hf : f ≫ C.torusIncl = (BC).map ψ) (u : Lie.AffinePoints (GmF).toGrp K) :
    u ≫ ψ.hom.hom =
      C.point ((Lie.affineBaseChangeEquiv F K (GmF).toGrp K).symm u ≫ f.hom.hom) := by
  have hc : f.hom.hom ≫ C.torusIncl.hom.hom = ((BC).map ψ).hom.hom :=
    congrArg (fun φ => φ.hom.hom) hf
  rw [point_eq, Category.assoc, hc, Lie.affineBaseChangeEquiv_target, MulEquiv.apply_symm_apply]

private theorem characterValue_factor
    (f : (BC).obj (GmF).toGrp ⟶ C.p.toSplitPinning.torus.toGrp) (χ : D.X)
    (u : Lie.AffinePoints (GmF).toGrp K) :
    Lie.characterValue (C.L.weight χ)
        ((Lie.affineBaseChangeEquiv F K (GmF).toGrp K).symm u ≫ f.hom.hom) =
      Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of F))
        (latticePairing _ (C.L.weight χ) (factorCocharacter (C := C) f))) u := by
  set f' : (torBC).obj GmF ⟶ C.p.toSplitPinning.torus := Additive.ofMul f
  set φ₀ := (characterLattice.baseChangeEquiv (algebraBaseMap F K) GmF isSplitTorus_gm).symm
    (f' ≫ C.L.weight χ)
  have hφ : characterLattice.baseChange (algebraBaseMap F K) GmF φ₀ = f' ≫ C.L.weight χ :=
    (characterLattice.baseChangeEquiv _ GmF isSplitTorus_gm).apply_symm_apply _
  have hpair : latticePairing _ (C.L.weight χ) (factorCocharacter (C := C) f) =
      gmEndEquiv F φ₀ := by
    rw [latticePairing_apply, Category.assoc, ← hφ, ← latticePairing_apply,
      latticePairing_baseChange, latticePairing_apply, Category.id_comp]
  rw [hpair, Gm.powerHom_gmEndEquiv]
  have h1 := Lie.characterValue_baseChange F K φ₀
    ((Lie.affineBaseChangeEquiv F K (GmF).toGrp K).symm u)
  rw [MulEquiv.apply_symm_apply, hφ] at h1
  rw [← h1]
  exact (Lie.characterValue_comp f' (C.L.weight χ) _).symm

/-- The cocharacter of the chart torus, over the separable closure, of a cocharacter of the
chart in its apartment: the base change of the cocharacter factors through the chart torus
(`Chart.exists_torusFactor`). -/
def InApartment.torusCocharacter {ψ : (GmF).toGrp ⟶ C.G} {w : D.X →ₗ[ℤ] ℤ}
    (hψ : C.InApartment ψ w) : cocharacterLattice C.p.toSplitPinning.torus :=
  factorCocharacter (C := C) (C.exists_torusFactor (T := GmF) ψ isSplitTorus_gm
    (fun s => (hψ s).imp fun _ h => h.1)).choose

/-- The base change of a cocharacter in the apartment is its cocharacter of the chart torus
followed by the chart torus inclusion. -/
theorem InApartment.baseChangeCocharacter_eq {ψ : (GmF).toGrp ⟶ C.G} {w : D.X →ₗ[ℤ] ℤ}
    (hψ : C.InApartment ψ w) :
    Dynamic.baseChangeCocharacter (algebraBaseMap F K) ψ =
      CommGroupScheme.groupHom hψ.torusCocharacter ≫ C.torusIncl :=
  baseChangeCocharacter_factor (C.exists_torusFactor (T := GmF) ψ isSplitTorus_gm
    (fun s => (hψ s).imp fun _ h => h.1)).choose_spec

/-- The pairing of the chart characters with the cocharacter of the chart torus of a cocharacter
in the apartment is the apartment pairing. The two agree on the base change of a uniformizer,
which has infinite order. -/
theorem InApartment.latticePairing_torusCocharacter {ψ : (GmF).toGrp ⟶ C.G}
    {w : D.X →ₗ[ℤ] ℤ} (hψ : C.InApartment ψ w) (χ : D.X) :
    latticePairing _ (C.L.weight χ) hψ.torusCocharacter = w χ := by
  have hf := (C.exists_torusFactor (T := GmF) ψ isSplitTorus_gm
    (fun s => (hψ s).imp fun _ h => h.1)).choose_spec
  -- the base-changed uniformizer and the corresponding point of the multiplicative group
  let c : Kˣ := Units.map (algebraMap F K).toMonoidHom (ClassFieldTheory.Local.localUniformizer F)
  let u : Lie.AffinePoints (GmF).toGrp K :=
    (Gm.affinePointsEquiv ((algSpec (CommRingCat.of F)).obj
      (Opposite.op (CommAlgCat.of F K))).hom).symm c
  have hpow (n : ℤ) :
      Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of F)) n) u = c ^ n := by
    rw [SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom]
    exact congrArg (· ^ n) (MulEquiv.apply_symm_apply _ c)
  obtain ⟨h, hu, hval⟩ := hψ u
  have hh := WeightImage.point_injective C (hu.symm.trans (point_factor hf u))
  have hvalue := hval χ
  rw [hh, characterValue_factor, hpow, hpow] at hvalue
  exact injective_zpow_iff_not_isOfFinOrder.mpr not_isOfFinOrder_uniformizer hvalue

/-- Over a field extension that is fpqc, inclusion in a represented subgroup functor of the chart
group is detected after base change to the separable closure. -/
theorem le_iff_baseChange {H : GroupScheme (Spec (CommRingCat.of F))}
    {U W : SubgroupFunctor C.G} {j : H ⟶ C.G} (hj : W.IsRepresentedBy j) :
    U ≤ W ↔ U.baseChange (algebraBaseMap F K) ≤ W.baseChange (algebraBaseMap F K) := by
  obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc F K
  let : Mono j.hom.hom := hj.1
  rw [← hj.2]
  exact (SubgroupFunctor.baseChange_le_range_iff _ j).symm

/-- **Sign criterion for parabolics.** For two cocharacters in the apartment of a chart, the
dynamic parabolic of the first lies in that of the second exactly when every root of the
subsystem on which the first pairing is nonnegative has nonnegative second pairing. -/
theorem InApartment.parabolic_le_iff {ψ ψ' : (GmF).toGrp ⟶ C.G} {w w' : D.X →ₗ[ℤ] ℤ}
    (hψ : C.InApartment ψ w) (hψ' : C.InApartment ψ' w') :
    Dynamic.parabolic ψ ≤ Dynamic.parabolic ψ' ↔
      ∀ a ∈ R, 0 ≤ w (D.datum.root a) → 0 ≤ w' (D.datum.root a) := by
  have hν := hψ.baseChangeCocharacter_eq
  have hν' := hψ'.baseChangeCocharacter_eq
  have hw := hψ.latticePairing_torusCocharacter
  have hw' := hψ'.latticePairing_torusCocharacter
  rw [le_iff_baseChange (Dynamic.rationalParabolicModel C.redG ψ').parabolic_rep,
    ← Dynamic.parabolic_baseChange, ← Dynamic.parabolic_baseChange, hν, hν',
    (relativeRootSignInclusions K _ (C.redG.baseChange_fieldPoint (algebraBaseMap F K)) _ _
      C.isMaximalSplitTorus_torusIncl hψ.torusCocharacter hψ'.torusCocharacter).1, relativeRoots_eq_roots]
  constructor
  · intro h a ha
    have := h _ ((C.mem_roots_torusIncl _).2 ⟨a, ha, rfl⟩)
    rwa [hw, hw'] at this
  · intro h α hα
    obtain ⟨a, ha, rfl⟩ := (C.mem_roots_torusIncl _).1 hα
    rw [hw, hw']
    exact h a ha

/-- **Zero criterion for centralizers.** For two cocharacters in the apartment of a chart, if
every root of the subsystem on which the first pairing vanishes has vanishing second pairing,
the centralizer of the first lies in that of the second. -/
theorem InApartment.centralizer_le {ψ ψ' : (GmF).toGrp ⟶ C.G} {w w' : D.X →ₗ[ℤ] ℤ}
    (hψ : C.InApartment ψ w) (hψ' : C.InApartment ψ' w')
    (h : ∀ a ∈ R, w (D.datum.root a) = 0 → w' (D.datum.root a) = 0) :
    Dynamic.centralizer ψ ≤ Dynamic.centralizer ψ' := by
  have hν := hψ.baseChangeCocharacter_eq
  have hν' := hψ'.baseChangeCocharacter_eq
  have hw := hψ.latticePairing_torusCocharacter
  have hw' := hψ'.latticePairing_torusCocharacter
  rw [le_iff_baseChange (Dynamic.rationalParabolicModel C.redG ψ').centralizer_rep,
    ← Dynamic.centralizer_baseChange, ← Dynamic.centralizer_baseChange, hν, hν']
  have hK := C.redG.baseChange_fieldPoint (algebraBaseMap F K)
  let : Smooth ((BC).obj C.G).X.hom := hK.smooth
  let : ConnectedSpace ((BC).obj C.G).X.left := hK.connectedSpace
  apply dynamicCentralizer_le_of_root_zero_imp dynamicConnected C.p.toSplitPinning.isSplitTorus
  rw [relativeRoots_eq_roots]
  intro α hα
  obtain ⟨a, ha, rfl⟩ := (C.mem_roots_torusIncl _).1 hα
  rw [hw, hw']
  exact h a ha

/-- Two cocharacters in the apartment of a chart have the same dynamic parabolic exactly when
their pairings have the same sign pattern on the roots of the subsystem. -/
theorem InApartment.parabolic_eq_iff {ψ ψ' : (GmF).toGrp ⟶ C.G} {w w' : D.X →ₗ[ℤ] ℤ}
    (hψ : C.InApartment ψ w) (hψ' : C.InApartment ψ' w') :
    Dynamic.parabolic ψ = Dynamic.parabolic ψ' ↔
      ∀ a ∈ R, (0 ≤ w (D.datum.root a) ↔ 0 ≤ w' (D.datum.root a)) := by
  rw [le_antisymm_iff, hψ.parabolic_le_iff hψ', hψ'.parabolic_le_iff hψ]
  exact ⟨fun h a ha => ⟨h.1 a ha, h.2 a ha⟩, fun h => ⟨fun a ha => (h a ha).1,
    fun a ha => (h a ha).2⟩⟩

/-- Two cocharacters in the apartment of a chart whose pairings vanish on the same roots of the
subsystem have the same centralizer. -/
theorem InApartment.centralizer_eq {ψ ψ' : (GmF).toGrp ⟶ C.G} {w w' : D.X →ₗ[ℤ] ℤ}
    (hψ : C.InApartment ψ w) (hψ' : C.InApartment ψ' w')
    (h : ∀ a ∈ R, (w (D.datum.root a) = 0 ↔ w' (D.datum.root a) = 0)) :
    Dynamic.centralizer ψ = Dynamic.centralizer ψ' :=
  le_antisymm (hψ.centralizer_le hψ' fun a ha => (h a ha).1)
    (hψ'.centralizer_le hψ fun a ha => (h a ha).2)

end Langlands.Endoscopy.Weighted.Facet.Chart
