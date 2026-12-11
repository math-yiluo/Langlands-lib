import Langlands.AbelianScheme.Tate.GlobalTorsionSections
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalIntegralFrame
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalIsoFrames

/-! # Actual isomorphisms between integral presentations of principal level -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL
open Langlands.GroupScheme.Tate (Index primeToIntegralFiniteAdeleModule toRational)
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    [Dat.ReferenceLattice]
    {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X Y : HarrisKottwitzPrimeLocalTuple Dat P s}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    (e : PrimeToPIso X Y) {a : HarrisGeometricPoint S}
    {η : X.AwayFrame hAway compatibility a} {ξ : Y.AwayFrame hAway compatibility a}

local notation "T" => Over.mk a.hom
local notation "Away" => (fun k : ℕ => Nat.Coprime k p)
local notation "g" => (Module.finrank ℚ E * n ^ 2)
local notation "V" => (Global.PrimeToFiniteAdeles p ⊗[ℚ] A)
local notation "Λ" => Dat.awayReferenceLattice
local notation "rat" => (primeToPRationalization p S)

/-- An actual isomorphism with polarization scalar one transports an integral
lift of the ordered full level to an integral lift of the transported level. -/
theorem PrimeToPIso.liftsFullLevel_awayFrameEquiv (k : Index Away)
    {F : FullLevel X.abelian g k.val} {G : FullLevel Y.abelian g k.val}
    (f : X.abelian ≅ Y.abelian) (hf : homToHomP p f.hom = e.iso.hom)
    (hs : e.scalar = 1) (hFG : mapTuple f.hom F.sections = G.sections)
    (hη : η.LiftsFullLevel k F) :
    (e.awayFrameEquiv a η).LiftsFullLevel k G := by
  obtain ⟨hint, hmark⟩ := hη
  let ζ := e.awayFrameEquiv a η
  have hmap (x : Tate.AwayAt X.abelian a.hom p) :
      toRational Y.abelian.toGrp T Away (Tate.map T Away f.hom x) =
        e.awayMap a (toRational X.abelian.toGrp T Away x) := by
    change toRational Y.abelian.toGrp T Away
        (GroupScheme.Tate.map T Away (AbelianScheme.groupHom f.hom) x) = _
    rw [← GroupScheme.Tate.rationalMap_toRational, PrimeToPIso.awayMap, ← hf,
      homPToHom0_homToHomP, homToHom0, Tate.rationalHomMap_ofHom]
    rfl
  have hsurj : Function.Surjective (Tate.map T Away f.hom) := by
    intro y
    refine ⟨Tate.map T Away f.inv y, ?_⟩
    rw [← AddMonoidHom.comp_apply, ← Tate.map_comp, f.inv_hom_id, Tate.map_id]
    rfl
  let ρ := Tate.rationalIso T Away (Functor.mapIso rat e.iso)
  have hintζ : ζ.IsIntegral := by
    constructor
    · intro w
      obtain ⟨x, rfl⟩ := ζ.1.surjective w
      rw [ζ.apply_mem_lattice_iff, ← η.apply_mem_lattice_iff, hint.1]
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨Tate.map T Away f.hom y, (hmap y).trans (congrArg (e.awayMap a) hy)⟩
      · rintro ⟨y, hy⟩
        obtain ⟨z, rfl⟩ := hsurj y
        exact ⟨z, ρ.injective ((hmap z).symm.trans hy)⟩
    · obtain ⟨hr, hv, b, hb⟩ := hint.2
      refine ⟨hr, hv, b, fun x y => ?_⟩
      change (1 : ℚˣ).val • Y.awayWeil hAway compatibility a
        ((e.awayFrameEquiv a η).1 x) ((e.awayFrameEquiv a η).1 y) = _
      have hq : PrimeLocalIntegers.toRat p e.scalar.val = 1 := by
        rw [hs]
        exact map_one _
      simpa only [PrimeToPIso.awayFrameEquiv_apply, e.awayWeil_awayMap,
        hq, one_smul] using hb x y
  let M := η.integralRealization hint
  let N := ζ.integralRealization hintζ
  have hred (v : Dat.awayReferenceResidue k.val) :
      Tate.levelMap T f.hom k.val (M.levelReductionEquiv k v) = N.levelReductionEquiv k v := by
    induction v using QuotientAddGroup.induction_on with
    | H x =>
      have hTx : Tate.map T Away f.hom (M.referenceLatticeEquiv x) =
          N.referenceLatticeEquiv x := by
        apply GroupScheme.Tate.away_toRational_injective Y.abelian.toGrp T p
        change toRational Y.abelian.toGrp T Away (Tate.map T Away f.hom
          (M.referenceLatticeEquiv x)) =
            toRational Y.abelian.toGrp T Away (N.referenceLatticeEquiv x)
        rw [hmap, η.integralRealization_referenceLatticeEquiv,
          ζ.integralRealization_referenceLatticeEquiv]
        rfl
      change Tate.levelMap T f.hom k.val
          (Tate.evaluation X.abelian T Away k (M.referenceLatticeEquiv x)) =
        Tate.evaluation Y.abelian T Away k (N.referenceLatticeEquiv x)
      rw [← Tate.evaluation_map, hTx]
  refine ⟨hintζ, fun i => ?_⟩
  rw [← hFG, fibreTuple_map, hmark i]
  exact hred _

variable [IsLocallyNoetherian S] [ConnectedSpace S]

/-- A prime-to-`p` isomorphism carrying the principal orbit of one integral lift
to that of another comes from an actual isomorphism carrying the ordered full
level. -/
theorem PrimeToPIso.exists_actualIso_of_principalOrbit (k : Index Away)
    {U : TameLevel D p} (hU : U.subgroup = Dat.awayPrincipalCongruence k.val)
    {F : FullLevel X.abelian g k.val} {G : FullLevel Y.abelian g k.val}
    (hη : η.LiftsFullLevel k F) (hξ : ξ.LiftsFullLevel k G)
    (ho : TameOrbit.mk U (fun x => (e.awayFrameEquiv a η).1 x) =
      TameOrbit.mk U (fun x => ξ.1 x)) :
    ∃ f : X.abelian ≅ Y.abelian, homToHomP p f.hom = e.iso.hom ∧
      homToHomP p f.inv = e.iso.inv ∧ mapTuple f.hom F.sections = G.sections := by
  obtain ⟨hintη, hmarkη⟩ := hη
  obtain ⟨hintξ, hmarkξ⟩ := hξ
  let := precomposition (D := D) (p := p) (Y.AwayTate a)
  let := primeToIntegralFiniteAdeleModule X.abelian.toGrp T hAway
  let := primeToIntegralFiniteAdeleModule Y.abelian.toGrp T hAway
  have hOrbit := RightOrbit.mk_eq_mk U.subgroup
    (fun x => (e.awayFrameEquiv a η).1 x) (fun x => ξ.1 x)
  change _ ↔ ∃ u : TameGroup D p, u ∈ U.subgroup ∧
    (fun x => ξ.1 x) = (fun x => (e.awayFrameEquiv a η).1 (x * (u.unop.val.1 : V)))
    at hOrbit
  obtain ⟨u, hu, he⟩ := hOrbit.mp ho
  have hu := (Dat.mem_awayPrincipalCongruence k.val u).mp (hU ▸ hu)
  let ρ := Tate.rationalIso T Away (Functor.mapIso rat e.iso)
  have hρ (x : V) : ξ.1 x = ρ (η.1 (x * (u.unop.val.1 : V))) :=
    congrFun he x
  have hmem (w : X.AwayTate a) : ρ w ∈ ξ.lattice ↔ w ∈ η.lattice := by
    obtain ⟨x, hx⟩ := ξ.1.surjective (ρ w)
    have hw := ρ.injective ((hρ x).symm.trans hx)
    rw [← hx, ξ.apply_mem_lattice_iff, ← hw, η.apply_mem_lattice_iff]
    exact (hu.1 x).symm
  obtain ⟨f, hf, hfInv⟩ := Tate.exists_iso_of_away_images torsionFiniteEtale
    (awayIndex_isUnit s) a.hom e.iso
    (fun x => by
      change ∃ y : Tate.AwayAt Y.abelian a.hom p,
        ρ (toRational X.abelian.toGrp T Away x) = toRational Y.abelian.toGrp T Away y
      obtain ⟨y, hy⟩ := (hintξ.1 _).mp ((hmem _).mpr ((hintη.1 _).mpr ⟨x, rfl⟩))
      exact ⟨y, hy.symm⟩)
    (fun y => by
      change ∃ x : Tate.AwayAt X.abelian a.hom p,
        ρ.symm (toRational Y.abelian.toGrp T Away y) = toRational X.abelian.toGrp T Away x
      have hy := (hintξ.1 _).mpr ⟨y, rfl⟩
      have hx := (hmem (ρ.symm (toRational Y.abelian.toGrp T Away y))).mp
        (by rwa [ρ.apply_symm_apply])
      obtain ⟨x, hx⟩ := (hintη.1 _).mp hx
      exact ⟨x, hx.symm⟩)
  refine ⟨f, hf, hfInv, ?_⟩
  let M := η.integralRealization hintη
  let N := ξ.integralRealization hintξ
  have hhom0 : homPToHom0 p X.abelian Y.abelian e.iso.hom = Rationalization.ofHom f.hom :=
    (congrArg (homPToHom0 p X.abelian Y.abelian) hf).symm.trans
      (homPToHom0_homToHomP p f.hom)
  have hred (x : Λ) :
      Tate.levelMap T f.hom k.val (M.levelReduction k x) = N.levelReduction k x := by
    let y : Λ := ⟨(x : V) * (u.unop.val.1 : V), (hu.1 x).mpr x.property⟩
    obtain ⟨z, hz⟩ := hu.2 x x.property
    have hxy := (M.levelReduction_eq_iff k y x).mpr ⟨z, Subtype.ext hz⟩
    have hmap : Tate.map T Away f.hom (M.referenceLatticeEquiv y) =
        N.referenceLatticeEquiv x := by
      apply GroupScheme.Tate.away_toRational_injective Y.abelian.toGrp T p
      change toRational Y.abelian.toGrp T Away
        (GroupScheme.Tate.map T Away (AbelianScheme.groupHom f.hom) (M.referenceLatticeEquiv y)) = _
      rw [← GroupScheme.Tate.rationalMap_toRational,
        η.integralRealization_referenceLatticeEquiv, ξ.integralRealization_referenceLatticeEquiv]
      change Tate.rationalMap T Away f.hom (η.1 y) = ξ.1 x
      rw [← Tate.rationalHomMap_ofHom, ← hhom0]
      exact (hρ x).symm
    rw [← hxy]
    change Tate.levelMap T f.hom k.val
      (Tate.evaluation X.abelian T Away k (M.referenceLatticeEquiv y)) =
        Tate.evaluation Y.abelian T Away k (N.referenceLatticeEquiv x)
    rw [← Tate.evaluation_map, hmap]
  have hquot (v : Dat.awayReferenceResidue k.val) :
      Tate.levelMap T f.hom k.val (M.levelReductionEquiv k v) = N.levelReductionEquiv k v := by
    induction v using QuotientAddGroup.induction_on with
    | H x => exact hred x
  funext i
  apply (Tate.levelSectionsEquiv a.hom a.finiteFibers torsionFiniteEtale
    Y.abelian k.val k.property.1 (awayIndex_isUnit s k)).injective
  apply Subtype.ext
  change fibreTuple (mapTuple f.hom F.sections) a.hom i = fibreTuple G.sections a.hom i
  rw [fibreTuple_map, hmarkη i, hmarkξ i]
  exact hquot _

#print axioms PrimeToPIso.liftsFullLevel_awayFrameEquiv
#print axioms PrimeToPIso.exists_actualIso_of_principalOrbit

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
