import Langlands.Endoscopy.Weighted.LeadingPositionsReduction
import Langlands.Endoscopy.Weighted.FacetMotionBridge
import Langlands.Endoscopy.Weighted.FacetExtensionProof
import Langlands.Endoscopy.Weighted.LeadingAbsoluteNormalized
import Langlands.Endoscopy.Weighted.LeadingAbsoluteProof
import Langlands.Endoscopy.Weighted.FacetGradeRestriction
import Langlands.Endoscopy.Weighted.FacetSubsystem
import Langlands.Endoscopy.Weighted.GeometricLieProof
import Langlands.Endoscopy.Weighted.LeadingConvergence
import Langlands.Endoscopy.Weighted.FacetCoordinatesProof
import Langlands.Endoscopy.Weighted.JointAction
import Langlands.Endoscopy.Weighted.LocalModelWeyl
import Langlands.Endoscopy.Weighted.FacetSubsystemLatticeProof
import Langlands.Endoscopy.Weighted.FacetChange
import Langlands.Endoscopy.Weighted.FacetPairedNormalizers
import Batteries.Tactic.OpenPrivate

/-! # Finite localization at a toral leading element -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel MulAction
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

namespace LeadingPositions

section Pieces

variable {G : Type*} {H : Type*} [Group G] [Group H] (j : H →* G) (K : Subgroup G)

theorem mem_piece_iff (a b : G) :
    b ∈ positionPiece j K a ↔ ∃ m : H, a⁻¹ * j m * b ∈ K := by
  constructor
  · rintro ⟨m, k, hk, rfl⟩
    refine ⟨m⁻¹, ?_⟩
    simpa [mul_assoc] using hk
  · rintro ⟨m, hm⟩
    refine ⟨m⁻¹, _, hm, ?_⟩
    simp [mul_assoc]

theorem piece_eq_iff (a b : G) :
    positionPiece j K a = positionPiece j K b ↔ b ∈ positionPiece j K a :=
  ⟨fun h => h ▸ PositionList.mem_self b, fun h => (PositionList.eq_of_mem h).symm⟩

end Pieces

variable {D : BasedDatum.{i,x,y}} {R T : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "Ω" => SeparableClosure F

/-- Two moves into the changed apartment lie in the same double coset exactly
when a rational point of the subgroup carries one target position to the other. -/
theorem piece_eq_iff_carries {C : Chart R P} {H : Chart T P} (a : H.G ⟶ C.G)
    {g₀ : GeometricLie.Points Ω C.G} {v w₁ w₂ : ToralPoint D ℚ}
    {K : Subgroup (rationalPoints C.G)} (hK : ∀ m, m ∈ K ↔ C.Fixes v m)
    {n₁ n₂ : rationalPoints C.G} (h₁ : C.CarriesTo g₀ v w₁ n₁) (h₂ : C.CarriesTo g₀ v w₂ n₂) :
    positionPiece (rationalPoints.map a) K n₁ = positionPiece (rationalPoints.map a) K n₂ ↔
      ∃ m, (C.rechart g₀).Carries w₂ w₁ (rationalPoints.map a m) := by
  rw [piece_eq_iff, mem_piece_iff]
  exact exists_congr fun m => (hK _).trans (h₂.fixes_iff h₁ _)

/-- The fixer condition of a move, from the full fixer and the extension property. -/
theorem fixer_iff {C : Chart R P} {H : Chart T P} (a : H.G ⟶ C.G)
    {g₀ : GeometricLie.Points Ω C.G} {v w : ToralPoint D ℚ}
    {K : Subgroup (rationalPoints C.G)} (hK : ∀ m, m ∈ K ↔ C.Fixes v m)
    {n : rationalPoints C.G} (hn : C.CarriesTo g₀ v w n)
    (hext : ∀ m, (C.rechart g₀).Carries w w (rationalPoints.map a m) ↔ H.Carries w w m)
    (m : rationalPoints H.G) :
    n⁻¹ * rationalPoints.map a m * n ∈ K ↔ H.Fixes w m := by
  rw [hK, hn.fixes_iff hn, hext, Chart.carries_self_iff]

section Centralizer

variable {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom H.X.hom] {z : RationalLie.Space G} {a : H ⟶ G}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The rational stabilizer of a Lie vector is the image of its represented centralizer. -/
theorem stabilizer_eq_range (ha : (Lie.elementCentralizer G z.toMul).IsRepresentedBy a) :
    stabilizer (rationalPoints G) z = (rationalPoints.map a).range := by
  ext n
  rw [mem_stabilizer_iff, MonoidHom.mem_range]
  change adjoint G F (AffineWeil.sectionsCoeffEquiv F G n) z = z ↔ _
  have e := Lie.mem_elementCentralizer_adjoint_iff G z.toMul (AffineWeil.sectionsCoeffEquiv F G n)
  have hid : ∀ Y : Additive (lieKernel G F),
      lieKernelMapLinear G (Algebra.ofId F F) Y = Y := fun Y => by
    apply Additive.toMul.injective
    exact lieKernelMap_id G Y.toMul
  rw [hid, ← ha.2, SubgroupFunctor.mem_range] at e
  change _ ↔ adjoint G F (AffineWeil.sectionsCoeffEquiv F G n) z = z at e
  rw [← e]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(AffineWeil.sectionsCoeffEquiv F H).symm y, ?_⟩
    apply (AffineWeil.sectionsCoeffEquiv F G).injective
    rw [AffineWeil.sectionsCoeffEquiv_target, MulEquiv.apply_symm_apply, hy]
  · rintro ⟨m, rfl⟩
    exact ⟨AffineWeil.sectionsCoeffEquiv F H m, by rw [AffineWeil.sectionsCoeffEquiv_target]⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom H.X.hom] in
/-- Geometric points centralizing the extended vector come from the represented centralizer. -/
theorem geometric_centralizer (ha : (Lie.elementCentralizer G z.toMul).IsRepresentedBy a)
    (c : GeometricLie.Points Ω G) :
    adjoint G Ω c (GeometricLie.extend Ω G z).val = (GeometricLie.extend Ω G z).val ↔
      ∃ a₁ : GeometricLie.Points Ω H, a₁ ≫ a.hom.hom = c := by
  have e := Lie.mem_elementCentralizer_adjoint_iff G z.toMul c
  rw [← ha.2, SubgroupFunctor.mem_range] at e
  exact e.symm

end Centralizer

theorem adjoint_inv_fix {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {g : GeometricLie.Points Ω G} {X : Additive (lieKernel G Ω)} (h : adjoint G Ω g X = X) :
    adjoint G Ω g⁻¹ X = X := by
  conv_lhs => rw [← h]
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem extend_smul' {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (n : rationalPoints G) (X : RationalLie.Space G) :
    adjoint G Ω (Lie.affineMap G (Algebra.ofId F Ω) (AffineWeil.sectionsCoeffEquiv F G n))
      (GeometricLie.extend Ω G X).val = (GeometricLie.extend Ω G (n • X)).val :=
  (GeometricLie.extend_smul Ω G n X).symm

/-- Lattice membership after a move, read in the changed apartment. -/
theorem mem_lattice_iff_bound {C : Chart R P} {g₀ : GeometricLie.Points Ω C.G}
    {v w : ToralPoint D ℚ} {n : rationalPoints C.G} (hn : C.CarriesTo g₀ v w n)
    (f : C.Coordinates) (d : ℚ) (Y : RationalLie.Space C.G) :
    n⁻¹ • Y ∈ f.lattice v d ↔ (C.rechart g₀).splitBound w d (GeometricLie.extend Ω C.G Y).val := by
  rw [← f.splitBound_iff, ← hn.bounds, extend_smul', smul_inv_smul]

/-- A toral vector with coordinates of depth `d` satisfies every bound of depth `d`. -/
theorem toral_bound (C : Chart R P) {Z₀ : ToralPoint D B.tameField} {d : ℚ}
    (h : ∀ χ, Z₀ χ ∈ P.graded.piece d) (w : ToralPoint D ℚ) :
    C.splitBound w d (C.expand (B.geometricPoint Z₀, 0)) := by
  refine ⟨fun χ => ?_, fun a => ?_⟩
  · simp only [LinearEquiv.symm_apply_apply]
    have e : ((d : ℝ) : WithTop ℝ) ≤
        LocalField.algebraicExtensionAddValuation F Ω (Z₀ χ).val ↔
          (d : WithTop ℚ) ≤ P.graded.val (Z₀ χ) := by
      rw [← P.val_eq]
      exact ratToRealTop_le_iff (a := (d : WithTop ℚ)) (b := P.graded.val (Z₀ χ))
    exact e.mpr ((P.graded.mem_piece _ _).mp (h χ))
  · simp

/-- The geometric input of position descent: a subgroup translate of the changed
apartment contains the rational position, by the absolute support statement. -/
theorem exists_translate {C : Chart R P} {H : Chart T P} (a : H.G ⟶ C.G)
    (g₀ : GeometricLie.Points Ω C.G) {z x : RationalLie.Space C.G}
    {Z₀ X₀ : ToralPoint D B.tameField} {a₀ : GeometricLie.Points Ω H.G} {v : ToralPoint D ℚ}
    {d : ℚ} (hc : (Lie.elementCentralizer C.G z.toMul).IsRepresentedBy a)
    (hz : (GeometricLie.extend Ω C.G z).val = (C.rechart g₀).expand (B.geometricPoint Z₀, 0))
    (hx : (GeometricLie.extend Ω C.G x).val = adjoint C.G Ω (a₀ ≫ a.hom.hom)
      ((C.rechart g₀).expand (B.geometricPoint (Z₀ + X₀), 0)))
    (habs : ∀ q : GeometricLie.Points Ω C.G,
      C.splitBound v d (adjoint C.G Ω q⁻¹ (C.expand (B.geometricPoint (Z₀ + X₀), 0))) →
      ∃ h : GeometricLie.Points Ω C.G,
        adjoint C.G Ω h (C.expand (B.geometricPoint Z₀, 0)) = C.expand (B.geometricPoint Z₀, 0) ∧
        h⁻¹ * q ∈ C.splitStabilizer v)
    (f : C.Coordinates) (n : rationalPoints C.G) (hn : n⁻¹ • x ∈ f.lattice v d) :
    ∃ a₁ : GeometricLie.Points Ω H.G, ∀ (d' : ℚ) (X : Additive (lieKernel C.G Ω)),
      (C.rechart g₀).splitBound v d' (adjoint C.G Ω ((a₁ ≫ a.hom.hom) *
        Lie.affineMap C.G (Algebra.ofId F Ω) (AffineWeil.sectionsCoeffEquiv F C.G n)) X) ↔
        C.splitBound v d' X := by
  set nb := Lie.affineMap C.G (Algebra.ofId F Ω) (AffineWeil.sectionsCoeffEquiv F C.G n)
  set h₁ := a₀ ≫ a.hom.hom
  set z₀ := C.expand (B.geometricPoint Z₀, 0)
  set x₀ := C.expand (B.geometricPoint (Z₀ + X₀), 0)
  have hb := (f.splitBound_iff v d (n⁻¹ • x)).mpr hn
  rw [← extend_smul', hx, Chart.rechart_expand] at hb
  have e1 : Lie.affineMap C.G (Algebra.ofId F Ω) (AffineWeil.sectionsCoeffEquiv F C.G n⁻¹) =
      nb⁻¹ := by
    simp only [nb, map_inv]
  rw [e1, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul] at hb
  obtain ⟨h, hh, hs⟩ := habs (g₀⁻¹ * h₁⁻¹ * nb) (by
    convert hb using 3
    group)
  have hcz : adjoint C.G Ω (g₀ * h⁻¹ * g₀⁻¹ * h₁⁻¹) (GeometricLie.extend Ω C.G z).val =
      (GeometricLie.extend Ω C.G z).val := by
    have h1 : adjoint C.G Ω h₁⁻¹ (GeometricLie.extend Ω C.G z).val =
        (GeometricLie.extend Ω C.G z).val :=
      adjoint_inv_fix ((geometric_centralizer hc h₁).mpr ⟨a₀, rfl⟩)
    rw [map_mul, Module.End.mul_apply, h1, hz, Chart.rechart_expand]
    rw [← Module.End.mul_apply, ← map_mul]
    have e2 : g₀ * h⁻¹ * g₀⁻¹ * g₀ = g₀ * h⁻¹ := by group
    rw [e2, map_mul, Module.End.mul_apply, adjoint_inv_fix hh]
  obtain ⟨a₁, ha₁⟩ := (geometric_centralizer hc _).mp hcz
  refine ⟨a₁, fun d' X => ?_⟩
  rw [ha₁, Chart.rechart_bound, ← Module.End.mul_apply, ← map_mul]
  have e3 : g₀⁻¹ * (g₀ * h⁻¹ * g₀⁻¹ * h₁⁻¹ * nb) = h⁻¹ * (g₀⁻¹ * h₁⁻¹ * nb) := by group
  rw [e3]
  exact hs d' X

theorem galois_comp {G G' : GroupScheme (Spec (CommRingCat.of F))} (e : G ⟶ G')
    (σ : Gal(Ω/F)) (y : GeometricLie.Points Ω G) :
    σ • (y ≫ e.hom.hom) = (σ • y) ≫ e.hom.hom := by
  show GaloisPoint.conjugate F Ω G' σ (y ≫ e.hom.hom) = GaloisPoint.conjugate F Ω G σ y ≫ e.hom.hom
  simp only [GaloisPoint.conjugate, affinePointMap_apply, Category.assoc]

theorem carries_one (C : Chart R P) (w : ToralPoint D ℚ) : C.Carries w w 1 := by
  refine Chart.carries_self_iff.mpr ⟨?_, fun d X => ?_⟩
  · unfold valuationHeight
    simp
  · simp

section Finite

open Langlands.AlgebraicGeometry.PointTopology
attribute [local instance] lieSpaceTop

open private space_properties from Langlands.Endoscopy.Weighted.LeadingConvergence

/-- Finitely many double cosets meet the elements moving the leading lift into a lattice. -/
theorem finite_pieces {C : Chart R P} {H : Chart T P} (a : H.G ⟶ C.G)
    (g₀ : GeometricLie.Points Ω C.G) {z : RationalLie.Space C.G} {Z₀ : ToralPoint D B.tameField}
    (hc : (Lie.elementCentralizer C.G z.toMul).IsRepresentedBy a)
    (hz : (GeometricLie.extend Ω C.G z).val = (C.rechart g₀).expand (B.geometricPoint Z₀, 0))
    (K : Subgroup (rationalPoints C.G))
    (hK : @IsOpen _ (rationalPointTopology F C.G.X) (K : Set (rationalPoints C.G)))
    (f : C.Coordinates) (v : ToralPoint D ℚ) (d : ℚ) :
    Set.Finite (positionPiece (rationalPoints.map a) K '' {n | n⁻¹ • z ∈ f.lattice v d}) := by
  let : TopologicalSpace (rationalPoints C.G) := rationalPointTopology F C.G.X
  have := rationalPoint_isTopologicalGroup F C.G
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have := rationalPoint_t2Space F C.G
  have := rationalPoint_locallyCompactSpace F C.G
  have := rationalPoint_secondCountableTopology F C.G
  have := (space_properties C).1
  have := (space_properties C).2
  have := RationalLie.adjoint_continuous C.G
  have hcl : IsClosed (orbit (rationalPoints C.G) z) :=
    RationalLie.closed_orbit_semisimple_local z
      (Chart.IsToralVector.semisimple (C := C.rechart g₀) ⟨_, hz⟩)
  exact PositionList.finite_of_closed z hcl (stabilizer_eq_range hc) hK
    (latticeTopology f v d).2.1

end Finite

variable {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}

/-- Apply the comparison of apartments to identity changes in the subgroup.
Both positions are admissible at the depth of the leading term. -/
theorem motion_of_across (hacr : FacetAcrossStatement.{i,x,y,r,u,u'})
    {N : ℕ} (hN : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) {H : Chart T P} {H' : Chart T Q}
    (b : H.Coordinates) (b' : H'.Coordinates) {U : Set D.I} (W : Words U) (u : Transport T k)
    (hH : H.NormalizedBy W) (hH' : H'.NormalizedBy W) (hu : H.Realizes u) (hu' : H'.Realizes u)
    {w₁ w₂ : ToralPoint D ℚ} {d : ℚ} (h₁ : u.Admissible w₁ d) (h₂ : u.Admissible w₂ d) :
    (∃ m, H.Carries w₂ w₁ m) → ∃ m, H'.Carries w₂ w₁ m := by
  rintro ⟨m, hm⟩
  obtain ⟨_, _, m', _, hm', _, _⟩ :=
    hacr hN hr W u hH hH' hu hu' (Set.Subset.refl T) (𝟙 H.G) (𝟙 H'.G)
      H.restricts_refl H'.restricts_refl 1 1 (H.pairedTransporters_one H') u
      (hu.rechart_of_eq_one (Category.comp_id _)) (hu'.rechart_of_eq_one (Category.comp_id _))
      b b' (b.rechartOfEq (Category.comp_id _)) (b'.rechartOfEq (Category.comp_id _))
      w₂ w₁ d h₂ h₁ ⟨m, (Chart.carriesTo_of_eq_one (Category.comp_id _)).mpr hm⟩
  exact ⟨m', (Chart.carriesTo_of_eq_one (Category.comp_id _)).mp hm'⟩

/-- Every rational element with the total vector in the lattice lies in the
double coset of a move given in both fields by `FacetAcrossStatement`. -/
theorem cover (hdesc : FacetPositionDescentStatement.{i,x,y,r,u})
    (hacr : FacetAcrossStatement.{i,x,y,r,u,u'}) {N : ℕ} (hN : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) {S : Set D.I} {C : Chart R P} {E : Chart R Q}
    {U : Set D.I} (W : Words U) (t : Transport R k) (hC : C.NormalizedBy W)
    (hE : E.NormalizedBy W) (ht : C.Realizes t) (ht' : E.Realizes t)
    {M : Chart S P} {M' : Chart S Q} (h : S ⊆ R) (i : M.G ⟶ C.G) (j : M'.G ⟶ E.G)
    (hi : C.Restricts M h i) (hj : E.Restricts M' h j)
    (g : GeometricLie.Points Ω M.G) (g' : GeometricLie.Points (SeparableClosure L) M'.G)
    (hp : M.PairedTransporters M' g g') (s : Transport R k)
    (hs : (C.rechart (g ≫ i.hom.hom)).Realizes s) (hs' : (E.rechart (g' ≫ j.hom.hom)).Realizes s)
    {H : Chart T P} (l : T ⊆ R) (a : H.G ⟶ C.G)
    (ha : (C.rechart (g ≫ i.hom.hom)).Restricts H l a) (hH : H.MaxApartment)
    (v : ToralPoint D ℚ) (d : ℚ) (hv : t.Admissible v d) {z x : RationalLie.Space C.G}
    {Z₀ X₀ : ToralPoint D B.tameField} {a₀ : GeometricLie.Points Ω H.G}
    (hc : (Lie.elementCentralizer C.G z.toMul).IsRepresentedBy a)
    (hz : (GeometricLie.extend Ω C.G z).val =
      (C.rechart (g ≫ i.hom.hom)).expand (B.geometricPoint Z₀, 0))
    (hx : (GeometricLie.extend Ω C.G x).val = adjoint C.G Ω (a₀ ≫ a.hom.hom)
      ((C.rechart (g ≫ i.hom.hom)).expand (B.geometricPoint (Z₀ + X₀), 0)))
    (habs : ∀ q : GeometricLie.Points Ω C.G,
      C.splitBound v d (adjoint C.G Ω q⁻¹ (C.expand (B.geometricPoint (Z₀ + X₀), 0))) →
      ∃ h : GeometricLie.Points Ω C.G,
        adjoint C.G Ω h (C.expand (B.geometricPoint Z₀, 0)) = C.expand (B.geometricPoint Z₀, 0) ∧
        h⁻¹ * q ∈ C.splitStabilizer v)
    (f : C.Coordinates) (b : E.Coordinates) (f₁ : (C.rechart (g ≫ i.hom.hom)).Coordinates)
    (b₁ : (E.rechart (g' ≫ j.hom.hom)).Coordinates)
    {K : Subgroup (rationalPoints C.G)} (hK : ∀ m, m ∈ K ↔ C.Fixes v m)
    (n : rationalPoints C.G) (hn : n⁻¹ • x ∈ f.lattice v d) :
    ∃ (w : ToralPoint D ℚ) (τ : s.grade w d ≃+ t.grade v d) (n₁ : rationalPoints C.G)
      (n₂ : rationalPoints E.G), s.Admissible w d ∧
      C.CarriesTo (g ≫ i.hom.hom) v w n₁ ∧ E.CarriesTo (g' ≫ j.hom.hom) v w n₂ ∧
      GradeEmbedding f f₁ (𝟙 C.G) n₁ τ.toAddMonoidHom ∧
      GradeEmbedding b b₁ (𝟙 E.G) n₂ τ.toAddMonoidHom ∧
      n ∈ positionPiece (rationalPoints.map a) K n₁ := by
  obtain ⟨a₁, ha₁⟩ := exists_translate a (g ≫ i.hom.hom) hc hz hx habs f n hn
  have htame : ∀ σ ∈ B.tameField.fixingSubgroup, σ • (g ≫ i.hom.hom) = g ≫ i.hom.hom :=
    fun σ hσ => by rw [galois_comp, hp.1 σ hσ]
  obtain ⟨w, m, hw, hm⟩ :=
    hdesc hN hr W t hC ht (g ≫ i.hom.hom) htame s hs l a ha hH v d hv n ⟨a₁, ha₁⟩
  obtain ⟨τ, n₁, n₂, h₁, h₂, e₁, e₂⟩ :=
    hacr hN hr W t hC hE ht ht' h i j hi hj g g' hp s hs hs' f b f₁ b₁ v w d hv hw ⟨_, hm⟩
  refine ⟨w, τ, n₁, n₂, hw, h₁, h₂, e₁, e₂, ?_⟩
  have hpe := (piece_eq_iff_carries a hK h₁ hm).mpr ⟨1, by
    rw [map_one]
    exact carries_one _ w⟩
  rw [hpe]
  refine ⟨m⁻¹, 1, K.one_mem, ?_⟩
  rw [map_inv, mul_one, inv_mul_cancel_left]

/-- The order of the Weyl group of a chart is a unit in the residue field. -/
theorem weylUnit (C : Chart R P) {N : ℕ} (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) :
    IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : k) := by
  let ρ : Unit →* D.datum.Aut := 1
  apply isUnit_of_dvd_unit (Nat.cast_dvd_cast C.L.weyl_dvd)
  apply isUnit_of_dvd_unit _ (hp.jointAction_unit hr ρ)
  exact Nat.cast_dvd_cast (Subgroup.card_dvd_of_le (show D.datum.weylGroup ≤
    jointAction D ρ from le_sup_left))

/-- Finite localization from position descent and comparison of apartments. -/
theorem leadingPositions_of_inputs : LeadingPositionsReductionStatement.{i,x,y,r,u,u'} := by
  intro hdesc hdesc' hacr hacr' D R S T k _ _ N hN hr F _ _ _ _ L _ _ _ _
    A B P A' B' Q C E U W t hC hE ht ht'
    M M' h i j hi hj g g' hp s hs hs' H H' l u hu a a' ha ha' hH hH' hHu hHu' v d Z hv _
    z x z' x' hO hO' f b f' b' J K K' hKf hKf'
  have hC' := hC.rechart (g ≫ i.hom.hom)
  have hE' := hE.rechart (g' ≫ j.hom.hom)
  have hHN : H.NormalizedBy W := hC'.restrict ha
  have hHN' : H'.NormalizedBy W := hE'.restrict ha'
  obtain ⟨f₁⟩ := coordinatesStatement hs
  obtain ⟨b₁⟩ := coordinatesStatement hs'
  have hres := subsystemLatticeStatement ha f₁ b
  have hres' := subsystemLatticeStatement ha' b₁ b'
  obtain ⟨Z₀, X₀, a₀, hL, hz, hx⟩ := hO.toral
  obtain ⟨Z₀', X₀', a₀', hL', hz', hx'⟩ := hO'.toral
  let Rel : rationalPoints C.G → rationalPoints E.G → Prop := fun n n' =>
    ∃ (w : ToralPoint D ℚ) (τ : u.grade w d →+ t.grade v d), s.Admissible w d ∧
      LeadingMove f b a K.K (g ≫ i.hom.hom) n τ ∧
      LeadingMove f' b' a' K'.K (g' ≫ j.hom.hom) n' τ
  have mk : ∀ (w : ToralPoint D ℚ) (τ : s.grade w d ≃+ t.grade v d) (n₁ : rationalPoints C.G)
      (n₂ : rationalPoints E.G), s.Admissible w d → C.CarriesTo (g ≫ i.hom.hom) v w n₁ →
      E.CarriesTo (g' ≫ j.hom.hom) v w n₂ → GradeEmbedding f f₁ (𝟙 C.G) n₁ τ.toAddMonoidHom →
      GradeEmbedding f' b₁ (𝟙 E.G) n₂ τ.toAddMonoidHom → Rel n₁ n₂ := by
    intro w τ n₁ n₂ hw h₁ h₂ e₁ e₂
    exact ⟨w, τ.toAddMonoidHom.comp (hu.includeGrade w d), hw,
      ⟨h₁, GradeEmbedding.restrict e₁ hres hu,
        fixer_iff a hKf h₁ (facetExtensionStatement hN hr W s hC' hs l a ha w w hw.1 hw.1)⟩,
      ⟨h₂, GradeEmbedding.restrict e₂ hres' hu,
        fixer_iff a' hKf' h₂ (facetExtensionStatement hN hr W s hE' hs' l a' ha' w w hw.1 hw.1)⟩⟩
  have hcovL : ∀ n ∈ {n : rationalPoints C.G | n⁻¹ • x ∈ f.lattice v d},
      ∃ p q, Rel p q ∧ n ∈ positionPiece (rationalPoints.map a) K.K p := by
    intro n hn
    obtain ⟨w, τ, n₁, n₂, hw, h₁, h₂, e₁, e₂, hmem⟩ :=
      cover hdesc hacr hN hr W t hC hE ht ht' h i j hi hj g g' hp s hs hs' l a ha hH v d hv
        hO.centralizer hz hx
        (leadingAbsolute_of_normalized leadingAbsolute C W hC (weylUnit C hN hr) hL v) f f' f₁ b₁
        hKf n hn
    exact ⟨n₁, n₂, mk w τ n₁ n₂ hw h₁ h₂ e₁ e₂, hmem⟩
  have hcovR : ∀ n ∈ {n : rationalPoints E.G | n⁻¹ • x' ∈ f'.lattice v d},
      ∃ p q, Rel p q ∧ n ∈ positionPiece (rationalPoints.map a') K'.K q := by
    intro n hn
    obtain ⟨w, τ, n₂, n₁, hw, h₂, h₁, e₂, e₁, hmem⟩ :=
      cover hdesc' hacr' hN hr W t hE hC ht' ht h j i hj hi g' g (Chart.PairedTransporters.symm hp)
        s hs' hs l a' ha' hH' v d hv hO'.centralizer hz' hx'
        (leadingAbsolute_of_normalized leadingAbsolute E W hE (weylUnit E hN hr) hL' v) f' f b₁ f₁
        hKf' n hn
    exact ⟨n₁, n₂, mk w τ n₁ n₂ hw h₁ h₂ e₁ e₂, hmem⟩
  have hfin : Set.Finite (positionPiece (rationalPoints.map a) K.K '' {p | ∃ q, Rel p q}) := by
    refine (finite_pieces a (g ≫ i.hom.hom) hO.centralizer hz K.K K.isOpen f v d).subset
      (Set.image_mono ?_)
    rintro p ⟨q, w, τ, hw, hp₁, -⟩
    show p⁻¹ • z ∈ f.lattice v d
    have hz₁ : (GeometricLie.extend (SeparableClosure F) C.G z).val =
        (C.rechart (g ≫ i.hom.hom)).expand (B.geometricPoint Z₀, 0) := hz
    rw [mem_lattice_iff_bound hp₁.carries f d z, hz₁]
    exact toral_bound _ (fun χ => (hL.leading.2 χ).1) w
  have he : ∀ p q p' q', Rel p q → Rel p' q' →
      (positionPiece (rationalPoints.map a) K.K p = positionPiece (rationalPoints.map a) K.K p' ↔
        positionPiece (rationalPoints.map a') K'.K q =
          positionPiece (rationalPoints.map a') K'.K q') := by
    rintro p q p' q' ⟨w₁, τ₁, hw₁, hp₁, hq₁⟩ ⟨w₂, τ₂, hw₂, hp₂, hq₂⟩
    rw [piece_eq_iff_carries a hKf hp₁.carries hp₂.carries,
      piece_eq_iff_carries a' hKf' hq₁.carries hq₂.carries]
    have h₁ : u.Admissible w₁ d := ⟨hu.position hw₁.1, hw₁.2⟩
    have h₂ : u.Admissible w₂ d := ⟨hu.position hw₂.1, hw₂.2⟩
    refine (exists_congr (facetExtensionStatement hN hr W s hC' hs l a ha w₂ w₁ hw₂.1 hw₁.1)).trans
      (Iff.trans ?_ (exists_congr
        (facetExtensionStatement hN hr W s hE' hs' l a' ha' w₂ w₁ hw₂.1 hw₁.1)).symm)
    exact ⟨motion_of_across hacr hN hr b b' W u hHN hHN' hHu hHu' h₁ h₂,
      motion_of_across hacr' hN hr b' b W u hHN' hHN hHu' hHu h₁ h₂⟩
  obtain ⟨m, p, q, hpl, hql, hR⟩ := PositionList.exists_paired Rel hfin hcovL hcovR he
  choose w τ hw using hR
  exact ⟨m, p, q, w, τ, hpl, hql, hw⟩

end LeadingPositions
end Langlands.Endoscopy.Weighted.Facet
