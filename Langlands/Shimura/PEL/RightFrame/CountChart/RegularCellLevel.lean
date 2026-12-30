import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularLevel
import Langlands.Covering.KazhdanPatterson.KPCellLattice

/-! # Diagonal reduction at one upper factor of the Harris CM tower -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

open NumberField Langlands.BaseChange Langlands.Conductor Langlands.Unramified
open Langlands.GeneralLinear.BlockShape Langlands.GeneralLinear.Iwasawa
open Langlands.KazhdanPatterson
open Langlands.Correspondence (sphericalSubgroup)
open CompactOpenLevel KottwitzUnramified

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology

namespace KottwitzUnramified

open Langlands.Global

attribute [local instance high] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion

/-- A sublevel containing the local factor still splits with this factor.
The new away subgroup is the inverse image of the sublevel by the away inclusion. -/
theorem map_finiteAdelicPointsSplit_of_localInclusion_mem
    {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] {τ : AlgebraInvolution ℚ A}
    {p : ℕ} [Fact p.Prime] {K V : Subgroup τ.FiniteAdelicPoints}
    {P : Subgroup (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p)))}
    {R : Subgroup (τ.PrimeToPoints p)}
    (hK : K.map (τ.finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (P.comap (τ.dividingLocalMap p
        ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod R)
    (hle : V ≤ K) (hP : ∀ x ∈ P, localInclusion p τ x ∈ V) :
    V.map (τ.finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (P.comap (τ.dividingLocalMap p
        ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod
        (V.comap (awayInclusion p τ)) := by
  let s := τ.finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero
  ext z
  obtain ⟨g, rfl⟩ := s.surjective z
  change s.toMulEquiv.toMonoidHom g ∈ V.map s.toMulEquiv.toMonoidHom ↔ _
  rw [Subgroup.mem_map_iff_mem s.injective]
  change g ∈ V ↔ τ.dividingLocalMap p ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩
    (s g).1 ∈ P ∧ awayInclusion p τ (s g).2 ∈ V
  rw [← dividingLocalEquiv_apply]
  change g ∈ V ↔ (localSplit p τ g).1 ∈ P ∧ awayInclusion p τ (localSplit p τ g).2 ∈ V
  constructor
  · intro hg
    have hx := localSplit_fst_mem hK (hle hg)
    refine ⟨hx, (V.mul_mem_cancel_left (hP _ hx)).mp ?_⟩
    rwa [localInclusion_mul_awayInclusion_localSplit]
  · rintro ⟨hx, hy⟩
    rw [← localInclusion_mul_awayInclusion_localSplit p τ g]
    exact V.mul_mem (hP _ hx) hy

end KottwitzUnramified

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A] {r q : ℕ} [Fact q.Prime]

namespace KottwitzLocal

omit [IsScalarTower E F A] in
/-- A local inclusion at another rational prime is trivial at the selected upper factor. -/
theorem adelicUpperFactorSplit_localInclusion_fst {σ : SecondKindInvolution E F A}
    (cq : UnramifiedChart σ (rationalPrimePlace q) (r + 1))
    (hq : IsSplitAbovePrime E F q) (w : UpperPlace E F q)
    {p : ℕ} [Fact p.Prime] (hpq : p ≠ q)
    (x : LocalPoints σ (rationalPrimePlace p)) :
    (adelicUpperFactorSplit cq hq w (localInclusion p σ.rationalInvolution x)).1 = 1 := by
  have h : (p : 𝓞 ℚ) ∉ (rationalPrimePlace q).asIdeal := by
    intro hm
    exact hpq (congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.symm.injective
      (eq_rationalPrimePlace p hm).symm))
  rw [adelicUpperFactorSplit_apply, finiteLocalMap_localInclusion_of_not_mem _ _ _ h, map_one]
  rfl

end KottwitzLocal

namespace PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart

open KottwitzLocal

variable (D : CentralSimpleUnitaryData E F A (r + 1))
  (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q) (r + 1))
  (hq : IsSplitAbovePrime E F q) (w : UpperPlace E F q) (U : SmallCMLevel D)

local notation "e" => adelicUpperFactorSplit cq hq w
local notation "J" => D.rationalInvolution.FiniteAdelicPoints
local notation "Y" => OtherUpperFactors r w × D.rationalInvolution.PrimeToPoints q
local notation "L" => (splitPlaceField w.1).Carrier
local notation "I" => (singletons (r + 1)).leviCongruenceSubgroup L

/-- The ordinary compact open level with diagonal reduction at the chosen upper
factor and the original projection on the complementary factors. -/
def regularCellOrdinaryLevel : CompactOpenLevel J :=
  let T : CompactOpenLevel (GeneralLinear (r + 1) L) :=
    ⟨(singletons (r + 1)).leviCongruenceOpenSubgroup L,
      (singletons (r + 1)).isCompact_leviCongruenceOpenSubgroup L⟩
  transport (e).symm (prod T (awayProjectionLevel e (inverseOpposite U.obj)))

set_option maxHeartbeats 600000 in
omit [IsScalarTower E F A] in
/-- Replace the spherical upper factor by diagonal reduction. Every chart splitting the
original level at a different rational prime splits the refined level at the same chart. -/
theorem exists_regularCellLevel {R : Subgroup Y}
    (hU : (inverseOpposite U.obj).subgroup.map (e).toMonoidHom =
      (sphericalSubgroup (splitPlaceField w.1) r).prod R) :
    ∃ U' : SmallCMLevel D,
      (inverseOpposite U'.obj).subgroup.map (e).toMonoidHom = (I).prod R ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≠ q →
        ∀ (c' : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1))
          (Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p)),
          (inverseOpposite U.obj).subgroup.map (D.rationalInvolution.finiteAdelicPointsSplit p
            (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
            (c'.level.comap (D.rationalInvolution.dividingLocalMap p
              ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway →
          ∃ Kaway', (inverseOpposite U'.obj).subgroup.map
            (D.rationalInvolution.finiteAdelicPointsSplit p
              (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
            (c'.level.comap (D.rationalInvolution.dividingLocalMap p
              ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway' := by
  let K := inverseOpposite U.obj
  let V := regularCellOrdinaryLevel D cq hq w U
  have hV : V.subgroup.map (e).toMonoidHom = (I).prod R := by
    rw [← subgroup_awayProjectionLevel_upperFactor cq hq w K hU]
    exact Subgroup.map_comap_eq_self_of_surjective (e).surjective _
  have hle : I ≤ sphericalSubgroup (splitPlaceField w.1) r := by
    simpa only [sphericalSubgroup, principalLevelSubgroup_zero] using
      (singletons (r + 1)).leviCongruenceSubgroup_le_integral L
  have hmem (g : J) : g ∈ V.subgroup ↔ g ∈ K.subgroup ∧ (e g).1 ∈ I := by
    have hm (H : Subgroup J) : g ∈ H ↔ e g ∈ H.map (e).toMonoidHom :=
      (Subgroup.mem_map_iff_mem (f := (e).toMonoidHom) (e).injective).symm
    rw [hm V.subgroup, hm K.subgroup, hV, hU, Subgroup.mem_prod, Subgroup.mem_prod]
    exact ⟨fun ⟨hi, hr⟩ => ⟨⟨hle hi, hr⟩, hi⟩, fun ⟨⟨_, hr⟩, hi⟩ => ⟨hi, hr⟩⟩
  have hVK : V.subgroup ≤ K.subgroup := fun g hg => ((hmem g).mp hg).1
  let ι := inverseOppositeContinuousEquiv (G := J)
  have hop : (transport ι V).subgroup ≤ U.obj.subgroup := by
    intro x hx
    have hg := hVK (show ι.symm x ∈ V.subgroup from hx)
    change ι (ι.symm x) ∈ U.obj.subgroup at hg
    rwa [ι.apply_symm_apply] at hg
  let U' : SmallCMLevel D := ⟨transport ι V, U.property.mono hop⟩
  have hU' : inverseOpposite U'.obj = V := by
    apply CompactOpenLevel.ext
    ext g
    change ι.symm (ι g) ∈ V.subgroup ↔ g ∈ V.subgroup
    rw [ι.symm_apply_apply]
  refine ⟨U', ?_, ?_⟩
  · rw [hU']
    exact hV
  · intro p hp hpq c' Kaway hs
    rw [hU']
    refine ⟨V.subgroup.comap (awayInclusion p D.rationalInvolution),
      map_finiteAdelicPointsSplit_of_localInclusion_mem (τ := D.rationalInvolution) (p := p)
        (P := c'.level) (R := Kaway) hs hVK ?_⟩
    intro x hx
    rw [hmem, adelicUpperFactorSplit_localInclusion_fst cq hq w hpq]
    exact ⟨localInclusion_mem hs hx, one_mem _⟩

omit [IsScalarTower E F A] in
/-- A strict weight gives regular support for every choice of the other coordinates. -/
theorem hasRegularSupportAt_regularCell {R : Subgroup Y}
    (hU : (inverseOpposite U.obj).subgroup.map (e).toMonoidHom = (I).prod R)
    (v : Lˣ) (hv : FML.ord L (v : L) = 1) (d : StrictWeight (r + 1)) (y : Y)
    {k : Type} [Zero k] (b : J → k) :
    HasRegularSupportAt D U q cq w.1 {(e).symm (diagonalUnits (uniformizerDiagonal v d.val), y)} b := by
  intro g hg _ k₁ hk₁ k₂ hk₂
  have hfirst (x : J) : (e x).1 = (baseCoordinatesMulEquiv cq hq
      (D.rationalInvolution.finiteLocalMap (rationalPrimePlace q) x)).1 w :=
    congrArg Prod.fst (adelicUpperFactorSplit_apply cq hq w x)
  have hmem (x : J) (hx : x ∈ (inverseOpposite U.obj).subgroup) : (e x).1 ∈ I := by
    have hm := Subgroup.mem_map_of_mem (e).toMonoidHom hx
    rw [hU] at hm
    exact hm.1
  unfold IsRegularAtPlace
  rw [← baseCoordinatesMulEquiv_fst_val cq hq _ w, ← hfirst]
  have hs := kpCell_strict (GeneralLinear.PositiveSpherical.isUniformizingElement_of_ord_eq_one hv).1 d
  apply kpRegularCell_regular hs
  rw [kpRegularCell, Hecke.TestFunction.mem_doubleCosetSet]
  refine ⟨_, hmem k₁ hk₁, _, hmem k₂ hk₂, ?_⟩
  rw [Finset.mem_singleton.mp hg, map_mul, map_mul, (e).apply_symm_apply]
  rfl

end PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart
end Langlands.Shimura
