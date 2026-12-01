import Langlands.Representation.Geometric.RepresentedGeometricLemmaStatement
import Langlands.Representation.Exponents.FullParabolicLeviFunctors
import Langlands.Representation.Aubert.General.Conjugation
import Langlands.Representation.Exponents.ArbitraryParabolicConjugation
import Langlands.Representation.LanglandsClassification.CrossLeviPieceWeylParameter

/-! # A full geometric-lemma piece as a conjugated parabolic induction -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Representation

variable {k : Type*} {G K : Type*} [CommRing k] [Group G] [Monoid K]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- An equivalence of representations restricts along a monoid homomorphism. -/
def Equiv.restrictAlongMonoidHom {ρ : Representation k G V} {σ : Representation k G W} (E : ρ.Equiv σ)
    (f : K →* G) : Representation.Equiv (ρ.comp f) (σ.comp f) :=
  Representation.Equiv.mk E.toLinearEquiv fun x =>
    LinearMap.ext fun v => LinearMap.congr_fun (E.isIntertwining' (f x)) v

/-- The linear automorphism `ρ g₀` of the space of a group representation. -/
def actionLinearEquiv (ρ : Representation k G V) (g₀ : G) : V ≃ₗ[k] V :=
  LinearEquiv.ofLinearMap (ρ g₀) (ρ g₀⁻¹)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Module.End.one_apply, LinearMap.id_apply])
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply, LinearMap.id_apply])

/-- Two homomorphisms into `G` that differ by conjugation by `g₀` give equivalent
restrictions of a representation of `G`; the equivalence is `ρ g₀`. -/
def equivCompOfConj (ρ : Representation k G V) (g₀ : G) {a b : K →* G}
    (hab : ∀ x, b x = g₀ * a x * g₀⁻¹) : Representation.Equiv (ρ.comp a) (ρ.comp b) :=
  Representation.Equiv.mk (actionLinearEquiv ρ g₀) fun x => by
    refine LinearMap.ext fun v => ?_
    change ρ g₀ (ρ (a x) v) = ρ (b x) (ρ g₀ v)
    rw [hab x, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      inv_mul_cancel_right]

end Representation

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance fullPieceAmbientTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  {P M N Q L U : GroupScheme (Spec (CommRingCat.of k))}
  {p : P ⟶ G} {l : M ⟶ P} {r : N ⟶ P} {hp : IsParabolicSubgroup p}
  {hr : LeviSubgroup.IsGeometricUnipotentRadical r} {hl : IsRationalLeviSubgroup l}
  {hmul : IsIso (subgroupMultiplication l r)}
  {q : Q ⟶ G} {lQ : L ⟶ Q} {rQ : U ⟶ Q} {hq : IsParabolicSubgroup q}
  {hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ} {hlQ : IsRationalLeviSubgroup lQ}
  {hmulQ : IsIso (subgroupMultiplication lQ rQ)} {z : rationalPoints G}


omit [TopologicalSpace k] [ValuativeRel k] [IsNonarchimedeanLocalField k] [T2Space k]
  [IsAffineHom G.X.hom] [LocallyCompactSpace (rationalPoints G)]
  [NonarchimedeanGroup (rationalPoints G)] in
/-- The point map of a composite is the composite of the point maps. -/
theorem rationalPoints_map_comp_apply' {X Y Z : GroupScheme (Spec (CommRingCat.of k))}
    (f : X ⟶ Y) (f' : Y ⟶ Z) (x : rationalPoints X) :
    rationalPoints.map (f ≫ f') x = rationalPoints.map f' (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [T2Space k]
  [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)] in
/-- The point map of the Levi inclusion `L ⟶ Q ⟶ G` is injective. -/
theorem rationalPoints_map_leviInclusion_injective (q : Q ⟶ G) (lQ : L ⟶ Q)
    (hq : IsParabolicSubgroup q) (hlQ : IsRationalLeviSubgroup lQ) :
    Function.Injective (rationalPoints.map (lQ ≫ q)) := by
  have := hlQ.isConnectedReductive.isAffineHom
  let := leviPointTopology lQ hlQ
  intro a b hab
  apply (leviPointsEquiv q lQ hq hlQ).injective
  apply Subtype.ext
  simpa only [leviPointsEquiv_apply_coe] using hab

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [T2Space k]
  [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)] in
/-- If a subgroup `X` of `L` is cut out as `L ∩ z⁻¹ Y z` on every test scheme, a point `w` of
`L(F)` lies in `X(F)` exactly when its `z`-conjugate lies in `Y(F)`. -/
theorem mem_pointImage_iff_of_range_eq_inf (q : Q ⟶ G) (lQ : L ⟶ Q)
    (hq : IsParabolicSubgroup q) (hlQ : IsRationalLeviSubgroup lQ) (z : rationalPoints G)
    {X Y : GroupScheme (Spec (CommRingCat.of k))} (x : X ⟶ L) (y : Y ⟶ G)
    (h : SubgroupFunctor.range (x ≫ lQ ≫ q) =
      SubgroupFunctor.range (lQ ≫ q) ⊓ SubgroupFunctor.range (y ≫ (G.innerIso z⁻¹).hom))
    (w : rationalPoints L) :
    w ∈ pointImage x ↔ z * rationalPoints.map (lQ ≫ q) w * z⁻¹ ∈ pointImage y := by
  have h' : pointImage (x ≫ lQ ≫ q) =
      pointImage (lQ ≫ q) ⊓ pointImage (y ≫ (G.innerIso z⁻¹).hom) := by
    rw [pointImage_eq_range_carrier, pointImage_eq_range_carrier, pointImage_eq_range_carrier, h]
    rfl
  have hconj : ∀ v : rationalPoints G,
      v ∈ pointImage (y ≫ (G.innerIso z⁻¹).hom) ↔ z * v * z⁻¹ ∈ pointImage y := by
    intro v
    rw [mem_pointImage_comp_innerIso, inv_inv]
  constructor
  · rintro ⟨w', rfl⟩
    have hw : rationalPoints.map (x ≫ lQ ≫ q) w' ∈ pointImage (x ≫ lQ ≫ q) := ⟨w', rfl⟩
    rw [h'] at hw
    rw [← rationalPoints_map_comp_apply']
    exact (hconj _).mp hw.2
  · intro hw
    have hmem : rationalPoints.map (lQ ≫ q) w ∈ pointImage (x ≫ lQ ≫ q) := by
      rw [h']
      exact ⟨⟨w, rfl⟩, (hconj _).mpr hw⟩
    obtain ⟨w', hw'⟩ := hmem
    refine ⟨w', rationalPoints_map_leviInclusion_injective q lQ hq hlQ ?_⟩
    rw [← rationalPoints_map_comp_apply']
    exact hw'

omit [TopologicalSpace k] [ValuativeRel k] [IsNonarchimedeanLocalField k] [T2Space k]
  [IsAffineHom G.X.hom] [LocallyCompactSpace (rationalPoints G)]
  [NonarchimedeanGroup (rationalPoints G)] in
/-- The Levi points of a parabolic lie in its points. -/
theorem levi_pointImage_le (p : P ⟶ G) (l : M ⟶ P) : pointImage (l ≫ p) ≤ pointImage p := by
  rintro _ ⟨m, rfl⟩
  exact ⟨rationalPoints.map l m, (rationalPoints_map_comp_apply' l p m).symm⟩

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [T2Space k] [IsAffineHom G.X.hom]
  [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)] in
/-- Conjugating by an element of the normalizer of a subgroup preserves membership. -/
theorem conj_mem_iff_of_mem_normalizer {X : Type*} [Group X] {H : Subgroup X} {a : X}
    (ha : a ∈ Subgroup.normalizer (H : Set X)) (b : X) : a * b * a⁻¹ ∈ H ↔ b ∈ H :=
  ((Subgroup.mem_normalizer_iff.mp ha) b).symm

namespace GeometricLemmaIntersectionDatum

variable (D : GeometricLemmaIntersectionDatum p l r hp hr hl hmul q lQ rQ hq hrQ hlQ hmulQ z)

/-- For a subgroup `M''` of `L(F)` conjugate by `g` to the Levi image `L'(F)` of `Q'`,
the homomorphism `M'' → M(F)`, `x ↦ e(g⁻¹ x g)` followed by the inclusion of `M'(F)`
in `M(F)`. -/
def conjugatedLeviHom (g : rationalPoints L) {M'' : Subgroup (rationalPoints L)}
    (hMM : ∀ x, x ∈ M'' ↔ g⁻¹ * x * g ∈ pointImage (D.lQ' ≫ D.q')) :
    M'' →* rationalPoints M :=
  haveI := hlQ.isConnectedReductive.isAffineHom
  letI := leviPointTopology lQ hlQ
  haveI := leviPoints_nonarchimedeanGroup q lQ hq hlQ
  letI := leviPointTopology D.lQ' D.hlQ'
  letI := leviPointTopology D.l' D.hl'
  (rationalPoints.map (D.l' ≫ D.p')).comp
    (D.e.toMonoidHom.comp
      ((leviPointsEquiv D.q' D.lQ' D.hq' D.hlQ').symm.toMonoidHom.comp
        (conjugationEquiv g hMM).toMonoidHom))

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [T2Space k]
  [LocallyCompactSpace (rationalPoints G)] in
theorem conjugatedLeviHom_apply (g : rationalPoints L) {M'' : Subgroup (rationalPoints L)}
    (hMM : ∀ x, x ∈ M'' ↔ g⁻¹ * x * g ∈ pointImage (D.lQ' ≫ D.q')) (x : M'') :
    haveI := hlQ.isConnectedReductive.isAffineHom
    letI := leviPointTopology lQ hlQ
    haveI := leviPoints_nonarchimedeanGroup q lQ hq hlQ
    letI := leviPointTopology D.lQ' D.hlQ'
    letI := leviPointTopology D.l' D.hl'
    D.conjugatedLeviHom g hMM x = rationalPoints.map (D.l' ≫ D.p')
      (D.e ((leviPointsEquiv D.q' D.lQ' D.hq' D.hlQ').symm (conjugationEquiv g hMM x))) :=
  rfl

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] in
set_option maxHeartbeats 1600000 in
/-- **A full piece is a conjugated induction.** If the first intersection parabolic
`P' = M ∩ zQz⁻¹` is all of `M`, and `P'' = M'' U''` is a decomposition of a subgroup of
`L(F)` conjugate by `g` to `Q'(F) = L'(F) U'(F)`, then the geometric-lemma piece
`i^L_{Q'} e^* r^M_{P'} σ` is equivalent to the normalized induction along `P''` of any
representation of `M''` equivalent to `σ` restricted along `conjugatedLeviHom`. -/
theorem nonempty_pieceFunctor_equiv_of_isIso [IsIso D.p']
    (σ : letI := leviPointTopology l hl; SmoothRep.{0, u, v} ℂ (rationalPoints M))
    (g : rationalPoints L) {P'' M'' U'' : Subgroup (rationalPoints L)}
    (h'' : letI := leviPointTopology lQ hlQ
      IsSemidirectDecomposition P'' M'' U'')
    (hU'' : letI := leviPointTopology lQ hlQ
      IsClosed (U'' : Set (rationalPoints L)))
    (hPP : ∀ x, x ∈ P'' ↔ g⁻¹ * x * g ∈ pointImage D.q')
    (hMM : ∀ x, x ∈ M'' ↔ g⁻¹ * x * g ∈ pointImage (D.lQ' ≫ D.q'))
    (hUU : ∀ x, x ∈ U'' ↔ g⁻¹ * x * g ∈ pointImage (D.rQ' ≫ D.q'))
    (τ : letI := leviPointTopology lQ hlQ; SmoothRep.{0, u, v} ℂ M'')
    (E : letI := leviPointTopology l hl; letI := leviPointTopology lQ hlQ
      Representation.Equiv (σ.representation.comp (D.conjugatedLeviHom g hMM))
        τ.representation) :
    letI := leviPointTopology lQ hlQ
    haveI := hlQ.isConnectedReductive.isAffineHom
    haveI := leviPoints_locallyCompactSpace q lQ hq hlQ
    haveI := leviPoints_nonarchimedeanGroup q lQ hq hlQ
    Nonempty ((D.pieceFunctor.obj σ).ρ.Equiv
      ((normalizedInductionFunctor h'' hU'').obj τ).representation) := by
  have := hl.isConnectedReductive.isAffineHom
  have := hlQ.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  let := leviPointTopology lQ hlQ
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  have := leviPoints_locallyCompactSpace q lQ hq hlQ
  have := leviPoints_nonarchimedeanGroup q lQ hq hlQ
  let := leviPointTopology D.l' D.hl'
  let := leviPointTopology D.lQ' D.hlQ'
  let J := (leviJacquetFunctor D.p' D.l' D.r' D.hp' D.hr' D.hl' D.hmul').obj σ
  let A := SmoothRep.pullback (leviPointsEquiv D.q' D.lQ' D.hq' D.hlQ').symm
    (SmoothRep.pullback D.e J)
  let hQ := isSemidirectDecomposition_pointImage D.q' D.lQ' D.rQ' D.hq'.isClosedSubgroup
    D.hrQ' D.hmulQ'
  let hUQ := isClosed_pointImage_comp D.q' D.rQ' D.hq'.isClosedSubgroup
    D.hrQ'.1.isClosedSubgroup
  let f₀ : M'' →* rationalPoints D.M' :=
    D.e.toMonoidHom.comp
      ((leviPointsEquiv D.q' D.lQ' D.hq' D.hlQ').symm.toMonoidHom.comp
        (conjugationEquiv g hMM).toMonoidHom)
  let EJ := Representation.Equiv.restrictAlongMonoidHom (fullParabolicLeviJacquetEquiv D.p' D.l' D.hp' D.hl'
    hl.isConnectedReductive D.r' D.hr' D.hmul' σ) f₀
  let E' : ((conjugationFunctor g hMM).obj A).representation.Equiv τ.representation :=
    EJ.trans E
  exact ⟨SmoothRep.equivOfIso (inductionConjugationIsoApp hQ h'' g hPP hMM hUU hUQ hU'' A ≪≫
    (normalizedInductionFunctor h'' hU'').mapIso (SmoothRep.mkIso E'))⟩


omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [T2Space k]
  [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)] in
/-- A point of `L(F)` lies in `Q'(F)` exactly when its `z`-conjugate lies in `P(F)`. -/
theorem mem_pointImage_q'_iff (w : rationalPoints L) :
    w ∈ pointImage D.q' ↔ z * rationalPoints.map (lQ ≫ q) w * z⁻¹ ∈ pointImage p :=
  mem_pointImage_iff_of_range_eq_inf q lQ hq hlQ z D.q' p D.parabolic_eq' w

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [T2Space k]
  [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)] in
/-- A point of `L(F)` lies in `L'(F)` exactly when its `z`-conjugate lies in `M(F)`. -/
theorem mem_pointImage_lQ'_iff (w : rationalPoints L) :
    w ∈ pointImage (D.lQ' ≫ D.q') ↔
      z * rationalPoints.map (lQ ≫ q) w * z⁻¹ ∈ pointImage (l ≫ p) :=
  mem_pointImage_iff_of_range_eq_inf q lQ hq hlQ z (D.lQ' ≫ D.q') (l ≫ p)
    (by simpa only [Category.assoc] using D.levi_eq') w

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [T2Space k]
  [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)] in
/-- A point of `L(F)` lies in `U'(F)` exactly when its `z`-conjugate lies in `N(F)`. -/
theorem mem_pointImage_rQ'_iff (w : rationalPoints L) :
    w ∈ pointImage (D.rQ' ≫ D.q') ↔
      z * rationalPoints.map (lQ ≫ q) w * z⁻¹ ∈ pointImage (r ≫ p) :=
  mem_pointImage_iff_of_range_eq_inf q lQ hq hlQ z (D.rQ' ≫ D.q') (r ≫ p)
    (by simpa only [Category.assoc] using D.radical_eq') w

omit [TopologicalSpace k] [ValuativeRel k] [IsNonarchimedeanLocalField k] [T2Space k]
  [IsAffineHom G.X.hom] [LocallyCompactSpace (rationalPoints G)]
  [NonarchimedeanGroup (rationalPoints G)] in
private theorem conj_rewrite (mS : rationalPoints M) (g x : rationalPoints L) :
    rationalPoints.map (l ≫ p) mS * z * (rationalPoints.map (lQ ≫ q) g)⁻¹ *
        rationalPoints.map (lQ ≫ q) x *
        (rationalPoints.map (l ≫ p) mS * z * (rationalPoints.map (lQ ≫ q) g)⁻¹)⁻¹ =
      rationalPoints.map (l ≫ p) mS *
        (z * rationalPoints.map (lQ ≫ q) (g⁻¹ * x * g) * z⁻¹) *
        (rationalPoints.map (l ≫ p) mS)⁻¹ := by
  simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc]

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [T2Space k]
  [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)] in
/-- With `n₀ = mS z g⁻¹` for `mS ∈ M(F)` and `g ∈ L(F)`, the subgroup `g Q'(F) g⁻¹` of `L(F)`
consists of the points `x` with `n₀ x n₀⁻¹ ∈ P(F)`. -/
theorem conj_mem_pointImage_q'_iff (mS : rationalPoints M) (g x : rationalPoints L) :
    g⁻¹ * x * g ∈ pointImage D.q' ↔
      rationalPoints.map (l ≫ p) mS * z * (rationalPoints.map (lQ ≫ q) g)⁻¹ *
          rationalPoints.map (lQ ≫ q) x *
          (rationalPoints.map (l ≫ p) mS * z * (rationalPoints.map (lQ ≫ q) g)⁻¹)⁻¹ ∈
        pointImage p := by
  rw [conj_rewrite, conj_mem_iff_of_mem_normalizer, D.mem_pointImage_q'_iff]
  exact Subgroup.le_normalizer (levi_pointImage_le p l ⟨mS, rfl⟩)

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [T2Space k]
  [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)] in
/-- With `n₀ = mS z g⁻¹`, the subgroup `g L'(F) g⁻¹` of `L(F)` consists of the points `x` with
`n₀ x n₀⁻¹ ∈ M(F)`. -/
theorem conj_mem_pointImage_lQ'_iff (mS : rationalPoints M) (g x : rationalPoints L) :
    g⁻¹ * x * g ∈ pointImage (D.lQ' ≫ D.q') ↔
      rationalPoints.map (l ≫ p) mS * z * (rationalPoints.map (lQ ≫ q) g)⁻¹ *
          rationalPoints.map (lQ ≫ q) x *
          (rationalPoints.map (l ≫ p) mS * z * (rationalPoints.map (lQ ≫ q) g)⁻¹)⁻¹ ∈
        pointImage (l ≫ p) := by
  rw [conj_rewrite, conj_mem_iff_of_mem_normalizer, D.mem_pointImage_lQ'_iff]
  exact Subgroup.le_normalizer ⟨mS, rfl⟩

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [T2Space k]
  [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)] in
/-- With `n₀ = mS z g⁻¹`, the subgroup `g U'(F) g⁻¹` of `L(F)` consists of the points `x` with
`n₀ x n₀⁻¹ ∈ N(F)`. -/
theorem conj_mem_pointImage_rQ'_iff (mS : rationalPoints M) (g x : rationalPoints L) :
    g⁻¹ * x * g ∈ pointImage (D.rQ' ≫ D.q') ↔
      rationalPoints.map (l ≫ p) mS * z * (rationalPoints.map (lQ ≫ q) g)⁻¹ *
          rationalPoints.map (lQ ≫ q) x *
          (rationalPoints.map (l ≫ p) mS * z * (rationalPoints.map (lQ ≫ q) g)⁻¹)⁻¹ ∈
        pointImage (r ≫ p) := by
  rw [conj_rewrite, conj_mem_iff_of_mem_normalizer, D.mem_pointImage_rQ'_iff]
  exact pointImage_le_normalizer p l r hr ⟨mS, rfl⟩

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [T2Space k]
  [LocallyCompactSpace (rationalPoints G)] in
/-- The ambient value of `conjugatedLeviHom`: `x ↦ z (g⁻¹ x g) z⁻¹`. -/
theorem map_conjugatedLeviHom (g : rationalPoints L) {M'' : Subgroup (rationalPoints L)}
    (hMM : ∀ x, x ∈ M'' ↔ g⁻¹ * x * g ∈ pointImage (D.lQ' ≫ D.q')) (x : M'') :
    rationalPoints.map (l ≫ p) (D.conjugatedLeviHom g hMM x) =
      z * rationalPoints.map (lQ ≫ q) (g⁻¹ * x * g) * z⁻¹ := by
  have := hlQ.isConnectedReductive.isAffineHom
  let := leviPointTopology lQ hlQ
  have := leviPoints_nonarchimedeanGroup q lQ hq hlQ
  let := leviPointTopology D.lQ' D.hlQ'
  let := leviPointTopology D.l' D.hl'
  rw [conjugatedLeviHom_apply]
  set w := (leviPointsEquiv D.q' D.lQ' D.hq' D.hlQ').symm (conjugationEquiv g hMM x) with hw_def
  have hw : rationalPoints.map (D.lQ' ≫ D.q') w = g⁻¹ * x * g := by
    rw [← leviPointsEquiv_apply_coe D.q' D.lQ' D.hq' D.hlQ', hw_def,
      ContinuousMulEquiv.apply_symm_apply, conjugationEquiv_apply]
  rw [D.e_apply, ← rationalPoints_map_comp_apply', ← rationalPoints_map_comp_apply', ← hw]
  have hcomp : D.φ.hom ≫ (D.l' ≫ D.p') ≫ l ≫ p =
      (D.lQ' ≫ D.q') ≫ (lQ ≫ q) ≫ (G.innerIso z).hom := by
    simpa only [Category.assoc] using D.φ_comp
  rw [hcomp, rationalPoints_map_comp_apply', rationalPoints_map_comp_apply',
    rationalPoints_map_innerIso]
  rfl

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [T2Space k] [IsAffineHom G.X.hom]
  [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)] in
/-- If the first intersection parabolic `P' = M ∩ zQz⁻¹` is all of `M`, then `M` lies in
`zLz⁻¹` on every test scheme. -/
theorem range_le_range_innerIso_of_isIso [IsIso D.p'] :
    SubgroupFunctor.range (l ≫ p) ≤ SubgroupFunctor.range (lQ ≫ q ≫ (G.innerIso z).hom) := by
  have : IsIso D.l' := D.hl'.isIso_of_isIso_parabolic (p := D.p') hl.isConnectedReductive
  have : IsIso (D.l' ≫ D.p') := inferInstance
  have h := D.levi_eq
  have he : D.l' ≫ D.p' ≫ l ≫ p = (asIso (D.l' ≫ D.p')).hom ≫ (l ≫ p) := by
    rw [asIso_hom, Category.assoc]
  rw [he, SubgroupFunctor.range_iso_comp] at h
  intro T x hx
  rw [h] at hx
  exact hx.2

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [T2Space k] [IsAffineHom G.X.hom]
  [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)] in
include D in
/-- A maximal split torus `i` of `G` lying in both `M` and `L` gives a normalizer
representative `mS z mT⁻¹` of `i` with `mS ∈ M(F)` and `mT ∈ L(F)`. -/
theorem exists_normalizerPoint_of_torus {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i) (iM : T.toGrp ⟶ M) (hiM : iM ≫ l ≫ p = i)
    (iL : T.toGrp ⟶ L) (hiL : iL ≫ lQ ≫ q = i) :
    ∃ (mS : rationalPoints M) (mT : rationalPoints L) (n : normalizerPoints i),
      n.val = rationalPoints.map (l ≫ p) mS * z * (rationalPoints.map (lQ ≫ q) mT)⁻¹ := by
  have hst : (D.t ≫ D.l' ≫ D.p') ≫ (l ≫ p) =
      (D.targetCommonTorusHom ≫ D.lQ' ≫ D.q') ≫
        (lQ ≫ q) ≫ (G.innerIso z).hom := by
    have h := congrArg (fun g => g ≫ (G.innerIso z).hom) D.targetCommonTorusHom_comp
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h.symm
  exact exists_normalizerPoint_of_commonSplitTorus_two hl.isConnectedReductive
    hlQ.isConnectedReductive
    (l ≫ p) (hl.isClosedSubgroup.comp hp.isClosedSubgroup)
    (lQ ≫ q) (hlQ.isClosedSubgroup.comp hq.isClosedSubgroup)
    i hi iM hiM iL hiL (D.t ≫ D.l' ≫ D.p')
    (D.targetCommonTorusHom ≫ D.lQ' ≫ D.q')
    (by simpa only [Category.assoc] using D.isMaximalSplitTorus)
    (by simpa only [Category.assoc] using D.targetCommonTorus_isMaximalSplitTorus_ambient) z hst

end GeometricLemmaIntersectionDatum

end Langlands.Aubert.General.RepresentedParabolic
