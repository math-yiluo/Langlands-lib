import Langlands.Endoscopy.GenericIntertwining.RationalSigns
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.Dynamic.LeviCocharacterCombination
import Langlands.GroupScheme.Rational.StandardLeviRootTransport
import Langlands.GroupScheme.Rational.StandardLeviSplitComponentProof

/-! # Transporting the block Levi and composing its lifts -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

open InversionProduct ClassicalTable SignedPermutation Induction

universe u v z

namespace BlockWeights

variable {m : ℕ}

theorem value_ne (d : BlockWeights m) (w : SignedPermutation m) (r : Root m) : d.value w r ≠ 0 := by
  rcases r with ⟨⟨⟨i, j⟩, h⟩, b⟩ | i
  · have hne : d.weight (w.perm i) ≠ d.weight (w.perm j) :=
      d.decreasing.injective.ne (w.perm.injective.ne (mem_pairs.mp h).ne)
    have hi := d.pos (w.perm i)
    have hj := d.pos (w.perm j)
    change (if w.neg i then -d.weight (w.perm i) else d.weight (w.perm i)) -
      (if w.neg j ^^ b then -d.weight (w.perm j) else d.weight (w.perm j)) ≠ 0
    split <;> split <;> omega
  · have hi := d.pos (w.perm i)
    simp only [value]
    split <;> omega

theorem Pattern.zeros {d₀ d₁ d₂ : BlockWeights m} {v σ : SignedPermutation m} {x y z : ℤ}
    (h : Pattern d₀ d₁ d₂ v σ x y z) : (x = 0 ↔ y = 0) ∧ (z = 0 ↔ y = 0) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨r, c, rfl, rfl, rfl⟩
  · simp
  · simp [mul_eq_zero, value_ne]

end BlockWeights

section Group

variable {A : Type u} [Group A] [TopologicalSpace A] {D E F : Parabolic A}
    (a : Lift D E) (b : Lift E F) (z : D.M)

/-- Choose the representative of a composite with a right Levi correction. -/
def Lift.composite : Lift D F where
  rep := b.rep * a.rep * z
  carries x := by
    have h : x ∈ D.M ↔ (z : A) * x * (z : A)⁻¹ ∈ D.M := by
      refine ⟨fun hx => D.M.mul_mem (D.M.mul_mem z.property hx) (D.M.inv_mem z.property),
        fun hx => ?_⟩
      simpa [mul_assoc] using D.M.mul_mem (D.M.mul_mem (D.M.inv_mem z.property) hx) z.property
    rw [h, a.carries, b.carries]
    simp only [mul_inv_rev, mul_assoc]

/-- Centrality gives the representative convention of `LiftProduct`. -/
def Lift.compositeProduct (hz : z ∈ Subgroup.center D.M) : LiftProduct a b (a.composite b z) :=
  ⟨z, hz, rfl⟩

end Group

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X
open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

variable {K : OpenSubgroup (RationalPoint k G.X)} {m : ℕ}
    {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {w : Lift (datum χ) (datum ξ)}


variable {s t e : cocharacterLattice S} {d₀ d₁ d₂ : BlockWeights m} {v σ : SignedPermutation m}

/-- The actual representatives transport the outer cocharacters into the middle frame. -/
structure Positions (i : S.toGrp ⟶ G) (s t e : cocharacterLattice S)
    (χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (g h : Γ) : Prop where
  source : moved χ g = CommGroupScheme.groupHom s ≫ i
  middle : ψ = CommGroupScheme.groupHom t ≫ i
  target : moved ξ h⁻¹ = CommGroupScheme.groupHom e ≫ i
  normalizes : h ∈ normalizerPoints i

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [LocallyOfFiniteType G.X.hom] in
theorem BlockPairings.centralizers (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (L : Level i K) :
    Dynamic.centralizer (CommGroupScheme.groupHom s ≫ i) =
      Dynamic.centralizer (CommGroupScheme.groupHom t ≫ i) ∧
    Dynamic.centralizer (CommGroupScheme.groupHom e ≫ i) =
      Dynamic.centralizer (CommGroupScheme.groupHom t ≫ i) := by
  constructor <;> apply le_antisymm <;>
    apply StandardLeviSplitComponent.dynamicCentralizer_le_of_zero_imp L.reductive
      L.torus.isSplitSubtorus.1 i <;> intro α hα
  · exact (H α hα).zeros.1.mp
  · exact (H α hα).zeros.1.mpr
  · exact (H α hα).zeros.2.mp
  · exact (H α hα).zeros.2.mpr

variable {g h : RationalPoint k G.X}

/-- Build the first lift by comparing zero roots. -/
def Positions.first (P : Positions i s t e χ ψ ξ g h)
    (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (L : Level i K) : Lift (datum χ) (datum ψ) :=
  RationalWeyl.lift χ ψ g (by rw [P.source, P.middle]; exact (H.centralizers L).1)

/-- Build the reverse comparison in the middle frame and invert its lift. -/
def Positions.second (P : Positions i s t e χ ψ ξ g h)
    (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (L : Level i K) : Lift (datum ψ) (datum ξ) where
  rep := h
  carries x := by
    have hu := (RationalWeyl.lift ξ ψ h⁻¹
      (by rw [P.target, P.middle]; exact (H.centralizers L).2)).carries (h * x * h⁻¹)
    change h * x * h⁻¹ ∈ (datum ξ).M ↔ h⁻¹ * (h * x * h⁻¹) * (h⁻¹)⁻¹ ∈ (datum ψ).M at hu
    simpa [mul_assoc] using hu.symm

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem OnTorus.conj (hc : OnTorus i χ) (hn : g ∈ normalizerPoints i) : OnTorus i (moved χ g) := by
  obtain ⟨d, rfl⟩ := hc
  let n : normalizerPoints i := ⟨g, hn⟩
  exact ⟨_, (groupHom_cocharacterAut_comp i n d).symm⟩

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem moved_mul (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (g h : Γ) :
    moved χ (g * h) = moved (moved χ h) g := by
  simp only [moved, innerIso_mul_hom, Category.assoc]

private theorem fixed_by_centralizer {B : Scheme.{u}} {A : GroupScheme B}
    (c : (Gm B).toGrp ⟶ A) (y : Over.mk (𝟙 B) ⟶ A.X)
    (hy : y ∈ (Dynamic.centralizer c).carrier (Over.mk (𝟙 B))) :
    c ≫ (A.innerIso y).hom = c := by
  refine hom_ext_points fun T x => ?_
  have hg : A.constantPoint y T ∈ (Dynamic.centralizer c).carrier T :=
    (Dynamic.centralizer c).comp_mem (T := Over.mk (𝟙 B))
      (Over.homMk T.hom (by simp)) hy
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom,
    (Dynamic.commute_cocharacter_of_mem_centralizer c hg x).eq, mul_inv_cancel_right]

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem moved_levi (hz : g ∈ levi χ) : moved χ g = χ :=
  fixed_by_centralizer χ g hz

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
    {U : Subgroup (RationalPoint k G.X)} {ρ : U →* ℂˣ}
    {p : LiftProduct a b w} {X : w.Segment ρ V}
    {r : Root m}

/-- A normalizing second representative suffices for all torus comparisons.
The composite representative may differ by a central element of the full source Levi. -/
theorem Positions.calibrated (P : Positions i s t e χ ψ ξ a.rep b.rep)
    (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (L : Level i K)
    (q : p.Split X) (move : MaximalMove v σ r) (hK : b.rep ∈ K)
    (B : RootBoxes.{z} m) (ca : Coordinates B (inversions v) a K)
    (cb : Coordinates B {r} b K) (cw : Coordinates B (inversions σ) w K)
    (hπ : IsSmooth X.π) (hl : ca.Integrates X.π q.first)
    (hr : cb.Integrates (a.act X.π) q.second) (hX : cw.Integrates X.π X.J) :
    q.Calibrated := by
  have ha : OnTorus i (moved χ a.rep) := ⟨s, P.source⟩
  have hψ : OnTorus i ψ := ⟨t, P.middle⟩
  have he : OnTorus i (moved ξ b.rep⁻¹) := ⟨e, P.target⟩
  have hξ := he.conj P.normalizes
  rw [← moved_mul, mul_inv_cancel] at hξ
  simp only [moved, innerIso_one_hom, Category.comp_id] at hξ
  have hw : OnTorus i (moved χ w.rep) := by
    rw [p.rep, moved_mul, moved_levi (χ := χ) p.z.property, moved_mul]
    exact ha.conj P.normalizes
  have hd : IsDistanceAdditive (moved χ a.rep) ψ (moved ξ b.rep⁻¹) := by
    rw [P.source, P.target, P.middle]
    exact H.distance L move
  exact RationalWeyl.calibrated q move L ha hψ (hψ.conj P.normalizes) hξ he hw hd hK B
    ca cb cw hπ hl hr hX

end RationalWeyl

end Langlands.Endoscopy.GenericIntertwining
