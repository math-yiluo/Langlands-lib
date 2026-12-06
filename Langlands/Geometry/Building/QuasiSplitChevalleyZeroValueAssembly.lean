import Langlands.Geometry.Building.QuasiSplitChevalleyApartment
import Langlands.Geometry.Building.ChevalleyValueLattices
import Langlands.Geometry.Building.SplitChevalleyAffineRootsProof
import Langlands.Geometry.Building.SpecialPointRootJumpDescent
import Langlands.Geometry.Building.ValuationBuildingIsoGeometry
import Langlands.Geometry.Building.RootFieldDescentValue
import Langlands.Geometry.Building.ApartmentZeroRootValue
import Langlands.GroupScheme.Rational.CompatiblePinningRestriction
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing
import Langlands.GroupScheme.Rational.TorusSplitPartTransfer
import Langlands.GroupScheme.Rational.RelativeSimpleReflectionInduction
import Langlands.GroupScheme.Rational.CompatiblePinningSimpleRestriction
import Langlands.GroupScheme.Rational.RootGeneratedWeylRepresentatives

/-! # Affine roots and specialness at a quasi-split Chevalley point from zero root values -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.BruhatTits Langlands.FieldTheory

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KPApartmentData

variable {k : Type u} [Field k]
  {S S' : CommGroupScheme (Spec (CommRingCat.of k))}
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  {i : S.toGrp ⟶ G} {j : S'.toGrp ⟶ H}
  [Mono i.hom.hom.left] [Mono j.hom.hom.left]
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {ω : kˣ → ℝ}
  (e : S ≅ S') (f : G ≅ H)
  (h : i ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ j)
  (D : KPApartmentData i ω)

/-- The affine roots of a transported apartment are the transported affine roots. -/
theorem transportedRoots_affineRoots_transport :
    AffineRootSystem.transportedRoots (D.apartmentTransportAffineEquiv e f h) D.affineRoots =
      (D.transport e f h).affineRoots := by
  have hfunc (ψ : D.Apartment →ᵃ[ℝ] ℝ) :
      AffineRootSystem.affineFunctionalTransport (D.apartmentTransportAffineEquiv e f h) ψ =
        D.affineFunctionalTransportEquiv e f h ψ := by
    ext x
    rfl
  ext ψ'
  obtain ⟨ψ, rfl⟩ :=
    (AffineRootSystem.affineFunctionalTransport (D.apartmentTransportAffineEquiv e f h)).surjective
      ψ'
  constructor
  · rintro ⟨ζ, hζ, hζψ⟩
    have hζeq := (AffineRootSystem.affineFunctionalTransport
      (D.apartmentTransportAffineEquiv e f h)).injective hζψ
    subst ζ
    rw [hfunc]
    exact (D.mem_affineRoots_transport_iff e f h ψ).mpr hζ
  · intro hψ
    rw [hfunc] at hψ
    exact ⟨ψ, (D.mem_affineRoots_transport_iff e f h ψ).mp hψ, rfl⟩

/-- Specialness is preserved and reflected by cross-torus apartment transport. -/
theorem isSpecialPoint_transport_iff (x : D.Apartment) :
    AffineRootSystem.IsSpecialPoint (D.transport e f h).affineRoots
        (D.apartmentTransportEquiv e f h x) ↔
      AffineRootSystem.IsSpecialPoint D.affineRoots x := by
  rw [← D.transportedRoots_affineRoots_transport e f h]
  exact AffineRootSystem.isSpecialPoint_transportedRoots_iff
    (D.apartmentTransportAffineEquiv e f h) D.affineRoots x

end KPApartmentData

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (P : GaloisCompatiblePinningData k K G)

local notation "b" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) P.torus
local notation "G_K" => baseChanged k K G
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) P.inclusion

private instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

private instance : Mono (j_K).hom.hom.left := by
  let : IsClosedImmersion (j_K).hom.hom.left := P.isMaximalTorus_baseChange.2.1
  infer_instance

/-- The split Chevalley origin over the splitting field is a special point. -/
theorem isSpecialPoint_henselianSplitChevalleyOrigin :
    AffineRootSystem.IsSpecialPoint (henselianChevalleyApartment hv hH P).affineRoots
      (henselianSplitChevalleyOrigin hv hH P) := by
  have hsplit := (splitChevalleyAffineRoots K G_K P.pinning
    P.pinning.chevalleyLieData.toChevalleyData P.pinning.chevalleyGroup
    (henselianSeparableAddValuation v hH K)
    (fun x : Kˣ => Multiplicative.toAdd (henselianUnitsOrder v hH K x))
    (henselianUnitsOrder_coe v hH K)
    (three_le_encard_range_henselianSeparableAddValuation v hH K hv)).2
  let : IsClosedImmersion P.pinning.inclusion.hom.hom.left := P.pinning.isMaximalTorus.2.1
  let : Mono P.pinning.inclusion.hom.hom.left := inferInstance
  exact (KPApartmentData.isSpecialPoint_transport_iff _ _ _ _ _).mpr hsplit

namespace IntegerValuationBuildingData

variable [FiniteDimensional k K] (B : IntegerValuationBuildingData v G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
  (hjc : IsClosedSubgroup P.inclusion)

local notation "s" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)
local notation "s_K" => CategoryTheory.Functor.map (CommGroupScheme.baseChange b) s

/-- Proportional relative roots have the same kernel on the apartment translations. -/
private theorem ker_rootForm_comp_mkQ_of_eval {a a' : relativeRoots B.i} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ w, RealTorusSpace.eval B.S a'.val w = c * RealTorusSpace.eval B.S a.val w) :
    LinearMap.ker ((rootForm B.i a').comp (rootAnnihilator B.i).mkQ) =
      LinearMap.ker ((rootForm B.i a).comp (rootAnnihilator B.i).mkQ) := by
  ext w
  simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
    Submodule.mkQ_apply, rootForm_mk, h, mul_eq_zero, hc, false_or]

omit [IsGalois k K] [FiniteDimensional k K] in
include hjc in
/-- The restriction of an absolute root of `T_K` to the maximal split torus is a relative
root. -/
theorem exists_relativeRoot_restrict_root
    (β : roots (T := T_K) (G := G_K) j_K) :
    ∃ a : relativeRoots B.i, s_K ≫ β.val = characterLattice.baseChange b B.S a.val := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  have hS : IsSplitTorus B.S.toGrp := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hT : IsSplitTorus (T_K).toGrp := P.isSplitTorus_baseChange
  have hf : CommGroupScheme.groupHom s ≫ P.inclusion = B.i := torusCentralizerFactor_comp B.i hj
  have hcent : (torusCentralizer (CommGroupScheme.groupHom s ≫ P.inclusion)).IsRepresentedBy
      P.inclusion := by rw [hf]; exact hj
  obtain ⟨a, ha⟩ := (characterLattice.baseChangeEquiv b B.S hS).surjective (s_K ≫ β.val)
  rw [characterLattice.baseChangeEquiv_apply] at ha
  have hSK : IsSplitTorus ((CommGroupScheme.baseChange b).obj B.S).toGrp := hS.baseChange b
  have : LocallyOfFiniteType (G_K).X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom b)
    infer_instance
  have hne := root_restrict_ne_zero_of_torusCentralizer k K s P.inclusion hS hT hcent β
  have hK : characterLattice.baseChange b B.S a ∈
      roots (T := (CommGroupScheme.baseChange b).obj B.S)
        ((GroupScheme.baseChange b).map (CommGroupScheme.groupHom s ≫ P.inclusion)) := by
    rw [Functor.map_comp]
    refine (mem_roots_comp_iff (T := T_K) hT hSK s_K j_K _).mpr
      ⟨by rw [ha]; exact hne, _, β.property, ha.symm⟩
  have hmem := (mem_roots_baseChange_iff (K := K) G B.S hS _ a).mp hK
  rw [hf] at hmem
  exact ⟨⟨a, hmem⟩, ha.symm⟩

include hv in
/-- **Specialness from zero root values.** If every relative root `a` has a proportional
relative root `a'` (equal to `a`, `2a` or `a/2`) with a rational root point of value zero at
the Chevalley point, the Chevalley point is special. -/
theorem isSpecialPoint_chevalleyPoint_of_hasZeroRootValue
    (hZ : ∀ a ∈ relativeRoots B.i, ∃ a' : characterLattice B.S,
      (a' = a ∨ a' = 2 • a ∨ 2 • a' = a) ∧
        B.apartment.HasZeroRootValue (B.chevalleyPoint hv hH P hj hjc) a') :
    AffineRootSystem.IsSpecialPoint B.affineRoots (B.chevalleyPoint hv hH P hj hjc) := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  have hS : IsSplitTorus B.S.toGrp := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hf : CommGroupScheme.groupHom s ≫ P.inclusion = B.i := torusCentralizerFactor_comp B.i hj
  refine isSpecialPoint_of_rootJumpDescent (iS := B.i) (iT := P.inclusion) (f := s) (hS := hS)
    (D := henselianChevalleyApartment hv hH P) (DS := B.apartment) P.isSplitTorus_baseChange hf
    (henselianSplitChevalleyOrigin hv hH P) (B.chevalleyPoint hv hH P hj hjc)
    (isSpecialPoint_henselianSplitChevalleyOrigin hv hH P) ?_
  intro ψ _ _
  obtain ⟨β, hβlin, -⟩ := ψ.2
  obtain ⟨a, ha⟩ := B.exists_relativeRoot_restrict_root P hj hjc ⟨β.val, β.property⟩
  have hform := rootForm_comp_torusFieldTranslationMap B.i P.inclusion s hS a β ha
  obtain ⟨a', ha', hz⟩ := hZ a.val a.property
  have ha'r := hz.mem_relativeRoots
  obtain ⟨g, hg, h0⟩ := hz
  refine ⟨⟨a', ha'r⟩, g, hg, h0, ?_⟩
  rw [hβlin, hform]
  rcases ha' with rfl | rfl | h2
  · rfl
  · exact ker_rootForm_comp_mkQ_of_eval B (c := 2) two_ne_zero fun w => by
      rw [eval_nsmul_char, Nat.cast_ofNat]
  · exact ker_rootForm_comp_mkQ_of_eval B (c := 1 / 2) (by norm_num) fun w => by
      change RealTorusSpace.eval B.S a' w = 1 / 2 * RealTorusSpace.eval B.S a.val w
      rw [← h2, eval_nsmul_char, Nat.cast_ofNat]
      ring

section Levels

attribute [local instance] rootsGaloisAction

omit [IsAffineHom G.X.hom] in
/-- Every rational point of a root group of a relative root without higher multiples is the
actual root-field point of an element of the root field. -/
theorem rootOrbitFieldPoint_surjective' [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [Smooth G.X.hom] {S T : CommGroupScheme (Spec (CommRingCat.of k))}
    (f : S ⟶ T) (j : T.toGrp ⟶ G) (hG : IsConnectedReductive G) (hjm : IsMaximalTorus j)
    (hS : IsSplitTorus S.toGrp)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T).toGrp)
    {a : characterLattice S} (ha : a ≠ 0)
    (hhigh : RelativeRoot.HasNoHigherRoots (CommGroupScheme.groupHom f ≫ j) a)
    (β : roots (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
      (G := (GroupScheme.baseChange (algebraBaseMap k K)).obj G)
      ((GroupScheme.baseChange (algebraBaseMap k K)).map j))
    (horbit : MulAction.orbit (K ≃ₐ[k] K) β = rootRestrictionFiber k K j f a) :
    Function.Surjective (rootOrbitFieldPoint k K f j hG hjm hS hT ha hhigh β horbit) := by
  intro g
  refine ⟨(rootOrbitFieldWeightSpaceEquiv (S := S) (T := T) (G := G) k K j f a hG hjm hS hT ha
    β horbit).symm (RelativeRoot.rootPointLieEquiv hS _ ha hhigh (Additive.ofMul g)), ?_⟩
  simp only [rootOrbitFieldPoint, AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply,
    toMul_ofMul]

omit [IsGalois k K] [FiniteDimensional k K] in
include hj hjc in
/-- The torus of the pinning is a maximal torus of `G`. -/
theorem isMaximalTorus_pinningInclusion : IsMaximalTorus P.inclusion := by
  have hf : CommGroupScheme.groupHom s ≫ P.inclusion = B.i := torusCentralizerFactor_comp B.i hj
  have hself : torusCentralizer P.inclusion = SubgroupFunctor.range P.inclusion :=
    le_antisymm ((torusCentralizer_le_of_factor P.inclusion B.i (CommGroupScheme.groupHom s)
      hf).trans hj.2.symm.le) (range_le_torusCentralizer P.inclusion)
  exact isMaximalTorus_of_torusCentralizer_eq
    ⟨K, inferInstance, inferInstance, P.isSplitTorus_baseChange⟩ hjc hself

include hv in
/-- **Levels of R1 affine roots from one zero value.** Let `a` be a relative root with `2a`
not a relative root and `β` an absolute root of `T_K` restricting to `a`. If some rational
point of `U_a(k)` has value zero at the Chevalley point `o`, an affine functional with
derivative `a` is an affine root exactly when its value at `o` lies in the value lattice of
the root field of `β`. -/
theorem mem_affineRoots_iff_of_hasZeroRootValue
    (a : relativeRoots B.i) (h2 : 2 • a.val ∉ relativeRoots B.i)
    (β : roots (T := T_K) (G := G_K) j_K)
    (hres : s_K ≫ β.val = characterLattice.baseChange b B.S a.val)
    (hZ : B.apartment.HasZeroRootValue (B.chevalleyPoint hv hH P hj hjc) a.val)
    (ψ : B.Apartment →ᵃ[ℝ] ℝ) (hψ : ψ.linear = rootForm B.i a) :
    ψ ∈ B.affineRoots ↔ ∃ n : ℤ, ψ (B.chevalleyPoint hv hH P hj hjc) =
      n * henselianValueStep hv hH (rootOrbitField k K P.inclusion β) := by
  classical
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  set o := B.chevalleyPoint hv hH P hj hjc with ho
  set step := henselianValueStep hv hH (rootOrbitField k K P.inclusion β) with hstep
  set ω := henselianSeparableAddValuation v hH (rootOrbitField k K P.inclusion β) with hω
  have hS : IsSplitTorus B.S.toGrp := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hT : IsSplitTorus (T_K).toGrp := P.isSplitTorus_baseChange
  have hf : CommGroupScheme.groupHom s ≫ P.inclusion = B.i := torusCentralizerFactor_comp B.i hj
  have hcent : (torusCentralizer (CommGroupScheme.groupHom s ≫ P.inclusion)).IsRepresentedBy
      P.inclusion := by rw [hf]; exact hj
  have hmaxf : IsMaximalSplitTorus (CommGroupScheme.groupHom s ≫ P.inclusion) := by
    rw [hf]; exact B.isMaximalSplitTorus
  have hR : HasRelativeRootSystem B.i :=
    relativeRootSystem k G B.isConnectedReductive B.S B.i B.isMaximalSplitTorus
  have hhigh0 : RelativeRoot.HasNoHigherRoots B.i a.val := by
    intro n hn hmem
    rcases hR.eq_one_or_two_of_nsmul_mem a.property hmem with h | h
    · omega
    · exact h2 (h ▸ hmem)
  have hhigh : RelativeRoot.HasNoHigherRoots (CommGroupScheme.groupHom s ≫ P.inclusion) a.val := by
    rw [hf]; exact hhigh0
  have ha : a.val ∈ relativeRoots (CommGroupScheme.groupHom s ≫ P.inclusion) := by
    rw [hf]; exact a.property
  have hjm : IsMaximalTorus P.inclusion := isMaximalTorus_pinningInclusion P B hj hjc
  have hβ : β ∈ rootRestrictionFiber k K P.inclusion s a.val := hres
  have horbit := rootOrbit_eq_restrictionFiber_of_torusCentralizer k K s P.inclusion hmaxf hjc
    hcent hT P.transportedRootDatum_isRootDatum a.val hβ
  have hE : RelativeRoot.HasOppositeFactorPairs (T := T_K) j_K := by
    have hrank := rootRankOneFactorization K G_K P.pinning.isConnectedReductive T_K j_K
      (P.isMaximalTorus_baseChange.isMaximalSplitTorus P.isSplitTorus_baseChange)
    exact fun a ha g hg hg1 => (hrank a ha g hg hg1).1.exists
  obtain ⟨c, hc⟩ := exists_torusFieldRestricted_value_rootOrbitFieldPoint k K s P.inclusion v hv
    hH B.isConnectedReductive hjm hS hT ha hhigh β horbit P.pinning.isConnectedReductive
    P.isMaximalTorus_baseChange hE (henselianChevalleyApartment hv hH P)
    (henselianSplitChevalleyOrigin hv hH P) (galoisAction_henselianSplitChevalleyOrigin hv hH P)
  -- the values at `o` on nontrivial root points
  have hvalues : ∀ g ∈ rootGroupPoints B.i a.val, g ≠ 1 →
      ∃ x : rootOrbitField k K P.inclusion β, x ≠ 0 ∧ o.val a.val g = ω x + ((c : ℝ) : WithTop ℝ) := by
    intro g hg hg1
    have hg' : g ∈ rootGroupPoints (CommGroupScheme.groupHom s ≫ P.inclusion) a.val := by
      rw [hf]; exact hg
    obtain ⟨x, hx⟩ := rootOrbitFieldPoint_surjective' s P.inclusion B.isConnectedReductive hjm hS hT
      ha.1 hhigh β horbit ⟨g, hg'⟩
    have hxg : (rootOrbitFieldPoint k K s P.inclusion B.isConnectedReductive hjm hS hT ha.1 hhigh β
        horbit x).val = g := congrArg Subtype.val hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply hg1
      rw [← hxg]
      unfold rootOrbitFieldPoint
      rw [AddEquiv.map_zero, AddEquiv.map_zero]
      rfl
    refine ⟨x, hx0, ?_⟩
    rw [← hxg]
    exact hc x hx0
  have hlat : ∀ x : rootOrbitField k K P.inclusion β, x ≠ 0 → ∃ n : ℤ, ω x = ((n * step : ℝ) : WithTop ℝ) := by
    intro x hx
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ω.ne_top_iff.mpr hx)
    have hmem : r ∈ realValueSet ω := ⟨x, hr.symm⟩
    rw [(henselianValueStep_spec hv hH (rootOrbitField k K P.inclusion β)).2] at hmem
    obtain ⟨n, hn⟩ := hmem
    exact ⟨n, by rw [← hr, ← hn]⟩
  have hattain : ∀ n : ℤ, ∃ x : rootOrbitField k K P.inclusion β, ω x = ((n * step : ℝ) : WithTop ℝ) := by
    intro n
    have hmem : (n * step : ℝ) ∈ valueLattice step := ⟨n, rfl⟩
    rw [← (henselianValueStep_spec hv hH (rootOrbitField k K P.inclusion β)).2] at hmem
    exact hmem
  -- the constant lies in the lattice
  obtain ⟨m, hm⟩ : ∃ m : ℤ, c = -(m * step) := by
    obtain ⟨g₀, hg₀, hg₀1, h₀⟩ := hZ.exists_ne_one
    obtain ⟨x₀, hx₀, hx₀v⟩ := hvalues g₀ hg₀ hg₀1
    obtain ⟨m, hm⟩ := hlat x₀ hx₀
    refine ⟨m, ?_⟩
    rw [h₀, hm, ← WithTop.coe_add] at hx₀v
    have := WithTop.coe_injective hx₀v
    linarith
  constructor
  · intro hmem
    obtain ⟨a', hlin', g, hg1, hgall⟩ := B.apartment.exists_rootDepthBoundary_of_affineRoot hmem
    have haa : a' = a := Langlands.BruhatTits.SpecialCompact.rootForm_injective_of_split hS B.i
      (hlin'.symm.trans hψ)
    subst haa
    have hg : g ∈ rootGroupPoints B.i a'.val := ((hgall o).1.1).1
    obtain ⟨x, hx0, hxv⟩ := hvalues g hg hg1
    obtain ⟨n, hn⟩ := hlat x hx0
    refine ⟨n - m, ?_⟩
    have h := (hgall o).2
    rw [hxv, hn, ← WithTop.coe_add] at h
    have := WithTop.coe_injective h
    push_cast
    linarith
  · rintro ⟨n, hn⟩
    obtain ⟨x, hx⟩ := hattain (n + m)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [AddValuation.map_zero] at hx
      exact WithTop.top_ne_coe hx
    let g := (rootOrbitFieldPoint k K s P.inclusion B.isConnectedReductive hjm hS hT ha.1 hhigh β
      horbit x).val
    have hgmem : g ∈ rootGroupPoints B.i a.val := by
      have := (rootOrbitFieldPoint k K s P.inclusion B.isConnectedReductive hjm hS hT ha.1 hhigh β
        horbit x).property
      have key : ∀ {i i' : B.S.toGrp ⟶ G}, i = i' → ∀ {g : rationalPoints G},
          g ∈ rootGroupPoints i a.val → g ∈ rootGroupPoints i' a.val := by
        intro i i' h g hg
        subst h
        exact hg
      exact key hf this
    have hval : o.val a.val g = ((ψ o : ℝ) : WithTop ℝ) := by
      rw [show o.val a.val g = ω x + ((c : ℝ) : WithTop ℝ) from hc x hx0, hx, hm,
        ← WithTop.coe_add, hn]
      congr 1
      push_cast
      ring
    refine ⟨a, hψ, fun hsub => ?_⟩
    have hmemψ : g ∈ B.apartment.affineRootGroup a ψ :=
      (B.apartment.mem_affineRootGroup_iff hψ o).mpr ⟨hgmem, hval.ge⟩
    obtain ⟨q, hq, d, hd, hqd⟩ := hsub hmemψ
    have hd' : d = 1 := by
      change d ∈ doubleRootGroupPoints B.i a.val at hd
      simpa only [doubleRootGroupPoints, h2, ↓reduceIte, Subgroup.mem_bot] using hd
    change q * d = g at hqd
    rw [hd', mul_one] at hqd
    rw [hqd] at hq
    have hgt := ((B.apartment.mem_affineRootGroupPlus_iff hψ o).mp hq).2
    rw [hval] at hgt
    exact lt_irrefl _ hgt

end Levels

section Induction

include hv in
/-- **Zero values from the simple roots.** If every restriction to `S` of a simple root of
the pinning has a zero value at the Chevalley point (at the root or at its double), every
nondivisible relative root has one. The proof transports zero values by the reflections
of the zero values at simple roots, which fix the Chevalley point. -/
theorem hasZeroRootValue_of_simple
    (hsimple0 : ∀ (α : P.pinning.base.support) (a : characterLattice B.S),
      P.restrictMap s ≫ P.pinning.rootDatum.root α = characterLattice.baseChange b B.S a →
      B.apartment.HasZeroRootValue (B.chevalleyPoint hv hH P hj hjc) a ∨
        B.apartment.HasZeroRootValue (B.chevalleyPoint hv hH P hj hjc) (2 • a)) :
    ∀ a ∈ relativeRoots B.i, (∀ c ∈ relativeRoots B.i, 2 • c ≠ a) →
      B.apartment.HasZeroRootValue (B.chevalleyPoint hv hH P hj hjc) a ∨
        B.apartment.HasZeroRootValue (B.chevalleyPoint hv hH P hj hjc) (2 • a) := by
  classical
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  set o := B.chevalleyPoint hv hH P hj hjc with ho
  have hS : IsSplitTorus B.S.toGrp := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hT : IsSplitTorus (T_K).toGrp := P.isSplitTorus_baseChange
  have hf : CommGroupScheme.groupHom s ≫ P.inclusion = B.i := torusCentralizerFactor_comp B.i hj
  have hcent : (torusCentralizer (CommGroupScheme.groupHom s ≫ P.inclusion)).IsRepresentedBy
      P.inclusion := by rw [hf]; exact hj
  have hmax : IsMaximalSplitTorus (CommGroupScheme.groupHom s ≫ P.inclusion) := by
    rw [hf]; exact B.isMaximalSplitTorus
  have hR : HasRelativeRootSystem B.i :=
    relativeRootSystem k G B.isConnectedReductive B.S B.i B.isMaximalSplitTorus
  have hfin : (relativeRoots B.i).Finite := hS.finite_relativeRoots B.i
  have hE : RelativeRoot.HasOppositeFactorPairs B.i := by
    have hrank := rootRankOneFactorization k G B.isConnectedReductive B.S B.i
      B.isMaximalSplitTorus
    exact fun a ha g hg hg1 => (hrank a ha g hg hg1).1.exists
  obtain ⟨ξ, hgen, hsimp⟩ := P.exists_genericCocharacter_simple_restrict s hS hT hmax hjc hcent
  rw [hf] at hgen hsimp
  have hQs : ∀ c ∈ simpleRelativeRoots B.i ξ,
      B.apartment.HasZeroRootValue o c ∨ B.apartment.HasZeroRootValue o (2 • c) := by
    intro c hc
    obtain ⟨α, hα⟩ := hsimp c hc
    exact hsimple0 α c hα
  have hrefl : ∀ c ∈ simpleRelativeRoots B.i ξ, ∃ (n : normalizerPoints B.i)
      (cor : cocharacterLattice B.S), n • o = o ∧ latticePairing B.S c cor = 2 ∧
        ∀ χ, weylAction B.i n χ = χ - latticePairing B.S χ cor • c := by
    intro c hc
    rcases hQs c hc with h | h
    · exact h.exists_reflection B.isConnectedReductive B.isMaximalSplitTorus hE
    · exact h.exists_reflection_of_two_smul B.isConnectedReductive B.isMaximalSplitTorus hE
  choose! n cor hno hcor hn using hrefl
  let D₀ := RelativeRootReflectionData.ofOppositeFactorPairs B.i hS hE
  let D' := D₀.update (simpleRelativeRoots B.i ξ) cor n hcor hn
  refine D'.induction_simpleRelativeRoots hR hS hfin hgen hQs ?_
  intro c hc a _ hQa
  have hcr : c ∈ relativeRoots B.i := (simpleRelativeRoots_subset_positive _ _ hc).1
  rw [D'.reflect_eq_weylAction hcr, D₀.update_representative_of_mem ⟨c, hcr⟩ hc]
  rcases hQa with h | h
  · exact Or.inl (h.weylAction (n c) (hno c hc))
  · right
    have h' := h.weylAction (n c) (hno c hc)
    have h2 : weylAction B.i (n c) (2 • a) = 2 • weylAction B.i (n c) a :=
      by rw [two_nsmul, two_nsmul, LinearEquiv.map_add]
    rwa [h2] at h'

include hv in
/-- **The two clauses of the target from zero values at simple roots.** -/
theorem affineRoots_and_isSpecialPoint_of_simple
    (hsimple0 : ∀ (α : P.pinning.base.support) (a : characterLattice B.S),
      P.restrictMap s ≫ P.pinning.rootDatum.root α = characterLattice.baseChange b B.S a →
      B.apartment.HasZeroRootValue (B.chevalleyPoint hv hH P hj hjc) a ∨
        B.apartment.HasZeroRootValue (B.chevalleyPoint hv hH P hj hjc) (2 • a)) :
    (∀ a : relativeRoots B.i, 2 • a.val ∉ relativeRoots B.i →
      (∀ c ∈ relativeRoots B.i, 2 • c ≠ a.val) →
      ∀ β : roots (T := T_K) (G := G_K) j_K,
        s_K ≫ β.val = characterLattice.baseChange b B.S a.val →
        ∀ ψ : B.Apartment →ᵃ[ℝ] ℝ, ψ.linear = rootForm B.i a →
          (ψ ∈ B.affineRoots ↔ ∃ n : ℤ, ψ (B.chevalleyPoint hv hH P hj hjc) =
            n * henselianValueStep hv hH (rootOrbitField k K P.inclusion β))) ∧
      AffineRootSystem.IsSpecialPoint B.affineRoots (B.chevalleyPoint hv hH P hj hjc) := by
  have hall := B.hasZeroRootValue_of_simple hv hH P hj hjc hsimple0
  have hR : HasRelativeRootSystem B.i :=
    relativeRootSystem k G B.isConnectedReductive B.S B.i B.isMaximalSplitTorus
  refine ⟨fun a h2 hhalf β hres ψ hψ => ?_, ?_⟩
  · have hz : B.apartment.HasZeroRootValue (B.chevalleyPoint hv hH P hj hjc) a.val := by
      rcases hall a.val a.property hhalf with h | h
      · exact h
      · exact absurd h.mem_relativeRoots h2
    exact B.mem_affineRoots_iff_of_hasZeroRootValue hv hH P hj hjc a h2 β hres hz ψ hψ
  · apply B.isSpecialPoint_chevalleyPoint_of_hasZeroRootValue hv hH P hj hjc
    intro a ha
    by_cases hdiv : ∃ c ∈ relativeRoots B.i, 2 • c = a
    · obtain ⟨c, hc, rfl⟩ := hdiv
      have hcnd : ∀ d ∈ relativeRoots B.i, 2 • d ≠ c := by
        intro d hd hdc
        subst hdc
        have h4 : (4 : ℕ) • d ∈ relativeRoots B.i := by
          rw [show (4 : ℕ) • d = 2 • 2 • d by rw [smul_smul]; norm_num]
          exact ha
        exact hR.nsmul_not_mem_of_three_le hd (by norm_num) h4
      rcases hall c hc hcnd with h | h
      · exact ⟨c, Or.inr (Or.inr rfl), h⟩
      · exact ⟨2 • c, Or.inl rfl, h⟩
    · push Not at hdiv
      rcases hall a ha hdiv with h | h
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨2 • a, Or.inr (Or.inl rfl), h⟩

end Induction

end IntegerValuationBuildingData

end Langlands.Geometry.Building
