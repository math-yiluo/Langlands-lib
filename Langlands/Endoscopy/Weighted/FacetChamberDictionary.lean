import Langlands.Endoscopy.Weighted.FacetChamberSigns
import Langlands.Endoscopy.Weighted.FacetApartmentSigns
import Langlands.Endoscopy.Weighted.FacetWeightSplitReduction

/-! # Chambers of the rational parabolics with a given Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GMFamily
open scoped CategoryTheory.MonObj ValuativeRel RealInnerProductSpace

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {R T T' : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F

namespace Chart

/-- The roots of a chart are closed under negation. -/
theorem neg_mem_roots (C : Chart R P) :
    ∀ a ∈ R, ∃ b ∈ R, D.datum.root b = -D.datum.root a := fun a ha =>
  let ⟨b, hb⟩ := C.exists_neg_root ⟨a, ha⟩
  ⟨b.val, b.property, hb⟩

variable {C : Chart R P} {L : Chart T P} {L' : Chart T' P} {h : T ⊆ R} {h' : T' ⊆ R}
  {l : L.G ⟶ C.G} {l' : L'.G ⟶ C.G} {Bm Bm' : IntegralModel ↥𝒪[F] F C.G}

/-- The integral pairing of a rational cocharacter in the apartment of `C` whose dynamic
parabolic is the given rational parabolic `Q` with Levi the restricted chart `L`. -/
def Restricts.pairing (hl : C.Restricts L h l) (Q : LocalParabolic Bm l) : D.X →ₗ[ℤ] ℤ :=
  (hl.exists_direction Q).choose_spec.choose

theorem Restricts.exists_cocharacter (hl : C.Restricts L h l) (Q : LocalParabolic Bm l) :
    ∃ ψ : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G,
      C.InApartment ψ (hl.pairing Q) ∧ (Dynamic.parabolic ψ).IsRepresentedBy Q.p ∧
        Dynamic.centralizer ψ = SubgroupFunctor.range l :=
  ⟨_, (hl.exists_direction Q).choose_spec.choose_spec⟩

/-- The pairing of a rational parabolic vanishes exactly on the roots of its Levi. -/
theorem Restricts.pairing_root_eq_zero_iff (hl : C.Restricts L h l) (Q : LocalParabolic Bm l)
    {a : D.I} (ha : a ∈ R) : hl.pairing Q (D.datum.root a) = 0 ↔ a ∈ T := by
  obtain ⟨ψ, hψ, -, hc⟩ := hl.exists_cocharacter Q
  exact hl.pairing_eq_zero_iff hψ hc ⟨a, ha⟩

/-- Inclusion of rational parabolics with restricted-chart Levis is inclusion of the roots of
nonnegative pairing. -/
theorem Restricts.range_le_iff (hl : C.Restricts L h l) (hl' : C.Restricts L' h' l')
    (Q : LocalParabolic Bm l) (Q' : LocalParabolic Bm' l') :
    SubgroupFunctor.range Q.p ≤ SubgroupFunctor.range Q'.p ↔
      ∀ a ∈ R, 0 ≤ hl.pairing Q (D.datum.root a) → 0 ≤ hl'.pairing Q' (D.datum.root a) := by
  obtain ⟨ψ, hψ, hp, -⟩ := hl.exists_cocharacter Q
  obtain ⟨ψ', hψ', hp', -⟩ := hl'.exists_cocharacter Q'
  rw [hp.2, hp'.2]
  exact hψ.parabolic_le_iff hψ'

/-- If the Lie algebra of a rational parabolic consists of the vectors whose root coordinates
vanish outside `q`, then a root of `C` lies in `q` exactly when the pairing of the parabolic is
nonnegative on it. -/
theorem Restricts.mem_iff_pairing_nonneg (hl : C.Restricts L h l) (Q : LocalParabolic Bm l)
    [IsAffineHom Q.P.X.hom] {q : Set D.I}
    (hlie : ∀ (X : ToralPoint D K) (z : R → K),
      C.expand (X, z) ∈ LinearMap.range (Lie.targetMapLinear Q.p K) ↔
        ∀ a : R, a.val ∉ q → z a = 0)
    (a : R) : a.val ∈ q ↔ 0 ≤ hl.pairing Q (D.datum.root a) := by
  classical
  obtain ⟨ψ, hψ, hp, -⟩ := hl.exists_cocharacter Q
  have key := (hψ.mem_range_iff_of_parabolic hp 0 (Pi.single a 1)).symm.trans
    (hlie 0 (Pi.single a 1))
  constructor
  · intro ha
    by_contra hneg
    rw [not_le] at hneg
    have h1 := key.mpr (fun b hb => Pi.single_eq_of_ne (fun hba => hb (by rw [hba]; exact ha)) 1)
      a hneg
    simp at h1
  · intro ha
    by_contra hq
    have h1 := key.mp (fun b hb => Pi.single_eq_of_ne
      (fun hba => (not_lt.mpr ha) (by rw [hba] at hb; exact hb)) 1) a hq
    simp at h1

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The real cocharacter of the pairing of a rational parabolic lies in the fixed apartment. -/
theorem Restricts.pairing_mem_flat {t : Transport R k} (ht : C.Realizes t)
    (e : V ≃ₗ[ℝ] RealCocharacters D) (hl : C.Restricts L h l) (Q : LocalParabolic Bm l) :
    e.symm (realDirection (hl.pairing Q)) ∈ t.flat e ∅ := by
  obtain ⟨ψ, hψ, -⟩ := hl.exists_cocharacter Q
  exact hψ.symm_realDirection_mem_flat ht e

end Chart

variable {S q : Set D.I} {t : Transport R k} {v₀ : ToralPoint D ℚ} {I : Set D.I} {W : Words I}
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

namespace Inherited

variable (Y : Inherited t S W v₀ e P)

/-- The chamber of root vectors of a rational parabolic with Levi `M`: the root vectors positive
at the point of the fixed apartment of its pairing. -/
def chamberOf (Q : LocalParabolic Y.base.model Y.i) : Finset (t.flat e ∅) :=
  posSet (t.rootVectors e R) (t.flatDirection e (Y.levi.pairing_mem_flat Y.realizes e Q))

theorem chamberOf_mem (Q : LocalParabolic Y.base.model Y.i) :
    Y.chamberOf Q ∈ GMFamily.parabolics (t.rootVectors e R) (t.inside e S) := by
  refine t.posSet_mem_parabolics e ?_ ?_
  · rw [t.mem_inside_iff e]
    intro a ha
    rw [Transport.inner_flatDirection]
    exact_mod_cast (Y.levi.pairing_root_eq_zero_iff Q (Y.sub ha)).mpr ha
  · intro a ha h0
    rw [Transport.inner_flatDirection] at h0
    exact (Y.levi.pairing_root_eq_zero_iff Q ha).mp (by exact_mod_cast h0)

/-- Chambers reverse the inclusion of rational parabolics with Levi `M`. -/
theorem chamberOf_subset_iff (Q Q' : LocalParabolic Y.base.model Y.i) :
    Y.chamberOf Q' ⊆ Y.chamberOf Q ↔ SubgroupFunctor.range Q.p ≤ SubgroupFunctor.range Q'.p := by
  rw [chamberOf, chamberOf, Transport.posSet_flatDirection_subset_iff Y.C.neg_mem_roots,
    Y.levi.range_le_iff Y.levi]

/-- The chamber of the `b`-th rational parabolic with Levi `M`. -/
def chamberMap (b : Fin (Y.parabolics.n + 1)) :
    GMFamily.parabolics (t.rootVectors e R) (t.inside e S) :=
  ⟨Y.chamberOf (Y.parabolics.chart b), Y.chamberOf_mem _⟩

theorem chamberMap_injective : Function.Injective Y.chamberMap := by
  intro b b' hbb
  have h : Y.chamberOf (Y.parabolics.chart b) = Y.chamberOf (Y.parabolics.chart b') :=
    congrArg Subtype.val hbb
  apply Y.parabolics.distinct
  refine le_antisymm ((Y.chamberOf_subset_iff _ _).mp ?_) ((Y.chamberOf_subset_iff _ _).mp ?_)
  · simp [h]
  · simp [h]

variable {Y}

namespace Parabolic

variable (J : Y.Parabolic T q)

omit [FiniteDimensional ℝ V] in
/-- A root of `G` lies in `q` exactly when the pairing of `J.Q` is nonnegative on it. -/
theorem mem_roots_iff (a : R) : a.val ∈ q ↔ 0 ≤ J.restricts.pairing J.Q (D.datum.root a) := by
  have := J.affineQ
  exact J.restricts.mem_iff_pairing_nonneg J.Q J.lie a

omit [FiniteDimensional ℝ V] in
/-- The pairing of `J.Q` vanishes exactly on the roots of `T`. -/
theorem pairing_eq_zero_iff {a : D.I} (ha : a ∈ R) :
    J.restricts.pairing J.Q (D.datum.root a) = 0 ↔ a ∈ T :=
  J.restricts.pairing_root_eq_zero_iff J.Q ha

/-- The point of the fixed apartment of the pairing of `J.Q`. -/
def facePoint : t.flat e ∅ :=
  t.flatDirection e (J.restricts.pairing_mem_flat Y.realizes e J.Q)

theorem posSet_facePoint :
    posSet (t.rootVectors e R) J.facePoint = t.rootVectors e (q \ T) := by
  rw [facePoint, Transport.posSet_flatDirection]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
  constructor
  · rintro ⟨ha, hpos⟩
    exact ⟨(J.mem_roots_iff ⟨a, ha⟩).mpr hpos.le,
      fun hT => hpos.ne' ((J.pairing_eq_zero_iff ha).mpr hT)⟩
  · rintro ⟨hq, hT⟩
    have ha := J.roots hq
    exact ⟨ha, lt_of_le_of_ne ((J.mem_roots_iff ⟨a, ha⟩).mp hq)
      (fun h0 => hT ((J.pairing_eq_zero_iff ha).mp h0.symm))⟩

include J in
/-- The root vectors of `q` outside `T` form a face. -/
theorem rootVectors_mem_faces :
    t.rootVectors e (q \ T) ∈ GMFamily.faces (t.rootVectors e R) (t.inside e S) := by
  rw [← J.posSet_facePoint]
  refine t.posSet_mem_faces e ?_
  rw [t.mem_inside_iff e]
  intro a ha
  rw [facePoint, Transport.inner_flatDirection]
  exact_mod_cast (J.pairing_eq_zero_iff (Y.sub ha)).mpr (J.contains ha)

include J in
/-- The Levi root vectors of the face of `J` are the root vectors of `T`. -/
theorem leviRoots_rootVectors :
    leviRoots (t.rootVectors e R) (t.rootVectors e (q \ T)) = t.rootVectors e T := by
  rw [← J.posSet_facePoint, facePoint,
    Transport.leviRoots_posSet_flatDirection Y.C.neg_mem_roots]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ha, h0⟩
    exact (J.pairing_eq_zero_iff ha).mp h0
  · intro hT
    exact ⟨J.sub hT, (J.pairing_eq_zero_iff (J.sub hT)).mpr hT⟩

/-- A rational parabolic with Levi `M` lies in `J.Q` exactly when its chamber contains the face
of `J`. -/
theorem range_le_iff (b : Fin (Y.parabolics.n + 1)) :
    SubgroupFunctor.range (Y.parabolics.chart b).p ≤ SubgroupFunctor.range J.Q.p ↔
      t.rootVectors e (q \ T) ⊆ Y.chamberOf (Y.parabolics.chart b) := by
  rw [← J.posSet_facePoint, facePoint, Inherited.chamberOf,
    Transport.posSet_flatDirection_subset_iff Y.C.neg_mem_roots, Y.levi.range_le_iff J.restricts]

end Parabolic

end Inherited

end Langlands.Endoscopy.Weighted.Facet
