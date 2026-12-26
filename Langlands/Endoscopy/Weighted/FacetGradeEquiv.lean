import Langlands.Endoscopy.Weighted.FacetAcross
import Langlands.Endoscopy.Weighted.FacetModelImage
import Langlands.Endoscopy.Weighted.FacetDescentProof

/-! # Grade isomorphisms induced by lattice-preserving maps -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "Ω" => SeparableClosure F

namespace Chart.Coordinates

/-- A map matching the lattices of two coordinate systems in every depth
also matches their strict lattices. -/
theorem strict_iff_of_lattice_iff {C C' : Chart R P} (f : C.Coordinates)
    (f' : C'.Coordinates) {v w : ToralPoint D ℚ}
    (φ : RationalLie.Space C.G → RationalLie.Space C'.G)
    (hφ : ∀ (d : ℚ) (X : RationalLie.Space C.G), φ X ∈ f'.lattice w d ↔ X ∈ f.lattice v d)
    (d : ℚ) (X : RationalLie.Space C.G) : φ X ∈ f'.strict w d ↔ X ∈ f.strict v d := by
  constructor
  · intro hX
    obtain ⟨δ, hδ, hX'⟩ := f'.exists_lattice_of_mem_strict hX
    exact f.lattice_add_le_strict hδ ((hφ (d + δ) X).mp hX')
  · intro hX
    obtain ⟨δ, hδ, hX'⟩ := f.exists_lattice_of_mem_strict hX
    exact f'.lattice_add_le_strict hδ ((hφ (d + δ) X).mpr hX')

/-- The additive bijection of lattices given by a lattice-matching additive
equivalence. -/
def latticeEquivOfLatticeIff {C C' : Chart R P} (f : C.Coordinates) (f' : C'.Coordinates)
    {v w : ToralPoint D ℚ} (φ : RationalLie.Space C.G ≃+ RationalLie.Space C'.G)
    (hφ : ∀ (d : ℚ) (X : RationalLie.Space C.G), φ X ∈ f'.lattice w d ↔ X ∈ f.lattice v d)
    (d : ℚ) : f.lattice v d ≃+ f'.lattice w d where
  toFun X := ⟨φ X.val, (hφ d X.val).mpr X.property⟩
  invFun Y := ⟨φ.symm Y.val,
    (hφ d (φ.symm Y.val)).mp (by rw [φ.apply_symm_apply]; exact Y.property)⟩
  left_inv X := Subtype.ext (φ.symm_apply_apply X.val)
  right_inv Y := Subtype.ext (φ.apply_symm_apply Y.val)
  map_add' X Y := Subtype.ext (map_add φ X.val Y.val)

theorem map_strict_of_lattice_iff {C C' : Chart R P} (f : C.Coordinates) (f' : C'.Coordinates)
    {v w : ToralPoint D ℚ} (φ : RationalLie.Space C.G ≃+ RationalLie.Space C'.G)
    (hφ : ∀ (d : ℚ) (X : RationalLie.Space C.G), φ X ∈ f'.lattice w d ↔ X ∈ f.lattice v d)
    (d : ℚ) :
    ((f.strict v d).comap (f.lattice v d).subtype).map
        (f.latticeEquivOfLatticeIff f' φ hφ d).toAddMonoidHom =
      (f'.strict w d).comap (f'.lattice w d).subtype := by
  ext Y
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact (f.strict_iff_of_lattice_iff f' φ hφ d X.val).mpr hX
  · intro hY
    refine ⟨(f.latticeEquivOfLatticeIff f' φ hφ d).symm Y, ?_,
      (f.latticeEquivOfLatticeIff f' φ hφ d).apply_symm_apply Y⟩
    change φ.symm Y.val ∈ f.strict v d
    rw [← f.strict_iff_of_lattice_iff f' φ hφ d, φ.apply_symm_apply]
    exact hY

/-- The additive isomorphism of grades induced by a lattice-matching additive
equivalence, through the two leading-term quotients. -/
def gradeEquivOfLatticeIff {C C' : Chart R P} (f : C.Coordinates) (f' : C'.Coordinates)
    {v w : ToralPoint D ℚ} (φ : RationalLie.Space C.G ≃+ RationalLie.Space C'.G)
    (hφ : ∀ (d : ℚ) (X : RationalLie.Space C.G), φ X ∈ f'.lattice w d ↔ X ∈ f.lattice v d)
    {t s : Transport R k} (d : ℚ)
    (ht : (f.leading v d).range = t.grade v d) (hs : (f'.leading w d).range = s.grade w d) :
    t.grade v d ≃+ s.grade w d :=
  (f.quotient v d t ht).symm.trans
    ((QuotientAddGroup.congr _ _ (f.latticeEquivOfLatticeIff f' φ hφ d)
      (f.map_strict_of_lattice_iff f' φ hφ d)).trans (f'.quotient w d s hs))

/-- The induced grade isomorphism sends the leading term of a lattice element
to the leading term of its image. -/
theorem leading_of_lattice_iff {C C' : Chart R P} (f : C.Coordinates) (f' : C'.Coordinates)
    {v w : ToralPoint D ℚ} (φ : RationalLie.Space C.G ≃+ RationalLie.Space C'.G)
    (hφ : ∀ (d : ℚ) (X : RationalLie.Space C.G), φ X ∈ f'.lattice w d ↔ X ∈ f.lattice v d)
    {t s : Transport R k} (d : ℚ)
    (ht : (f.leading v d).range = t.grade v d) (hs : (f'.leading w d).range = s.grade w d)
    (X : f.lattice v d) (a : t.grade v d) (ha : f.leading v d X = a.val) :
    f'.leading w d ⟨φ X.val, (hφ d X.val).mpr X.property⟩ =
      (f.gradeEquivOfLatticeIff f' φ hφ d ht hs a).val := by
  have ea : a = f.reduce v d t ht.le X := Subtype.ext ha.symm
  subst ea
  have e : (f.quotient v d t ht).symm (f.reduce v d t ht.le X) =
      (QuotientAddGroup.mk X : f.lattice v d ⧸ _) := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  change _ = (f'.quotient w d s hs (QuotientAddGroup.congr _ _
    (f.latticeEquivOfLatticeIff f' φ hφ d) (f.map_strict_of_lattice_iff f' φ hφ d)
    ((f.quotient v d t ht).symm (f.reduce v d t ht.le X)))).val
  rw [e]
  rfl

end Chart.Coordinates

/-- For two charts realizing transports at positions, an additive
equivalence of rational Lie algebras matching the lattices in every depth
induces, in every depth, an additive isomorphism of the grades that sends
leading terms to leading terms. -/
theorem Chart.Coordinates.exists_gradeEquiv_of_lattice_iff {C C' : Chart R P}
    {t s : Transport R k} (ht : C.Realizes t) (hs : C'.Realizes s) {v w : ToralPoint D ℚ}
    (hv : t.Position v) (hw : s.Position w) (f : C.Coordinates) (f' : C'.Coordinates)
    (φ : RationalLie.Space C.G ≃+ RationalLie.Space C'.G)
    (hφ : ∀ (d : ℚ) (X : RationalLie.Space C.G), φ X ∈ f'.lattice w d ↔ X ∈ f.lattice v d) :
    ∃ τ : ∀ d : ℚ, t.grade v d ≃+ s.grade w d,
      ∀ (d : ℚ) (X : f.lattice v d) (a : t.grade v d), f.leading v d X = a.val →
        f'.leading w d ⟨φ X.val, (hφ d X.val).mpr X.property⟩ = (τ d a).val :=
  ⟨fun d => f.gradeEquivOfLatticeIff f' φ hφ d ((descent ht).2 f v d hv).2
      ((descent hs).2 f' w d hw).2,
    fun d => f.leading_of_lattice_iff f' φ hφ d _ _⟩

namespace Chart

theorem geometricAdjoint_mul_inv (C : Chart R P) (n : rationalPoints C.G)
    (Y : Additive (lieKernel C.G Ω)) :
    C.geometricAdjoint n (C.geometricAdjoint n⁻¹ Y) = Y := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- A move into the conjugate chart pulls back the lattices of the conjugate
chart at `w` to the lattices of the original chart at `v`. -/
theorem CarriesTo.inv_smul_mem_lattice_iff {C : Chart R P} {g : GeometricLie.Points Ω C.G}
    {v w : ToralPoint D ℚ} {n : rationalPoints C.G} (hn : C.CarriesTo g v w n)
    (f : C.Coordinates) (f' : (C.rechart g).Coordinates) (d : ℚ) (X : RationalLie.Space C.G) :
    n⁻¹ • X ∈ f.lattice v d ↔ X ∈ f'.lattice w d := by
  rw [← f.splitBound_iff, ← f'.splitBound_iff, extend_smul]
  have e := hn.bounds d (C.geometricAdjoint n⁻¹ (GeometricLie.extend Ω C.G X).val)
  have e' : adjoint C.G Ω (Lie.affineMap C.G (Algebra.ofId F Ω)
      (AffineWeil.sectionsCoeffEquiv F C.G n))
      (C.geometricAdjoint n⁻¹ (GeometricLie.extend Ω C.G X).val) =
      (GeometricLie.extend Ω C.G X).val :=
    C.geometricAdjoint_mul_inv n _
  rw [e'] at e
  exact e.symm

/-- The adjoint action of `n⁻¹`, from the rational Lie algebra of a conjugate
chart to that of the original chart (the two charts have the same group). -/
def rechartInvAdjoint (C : Chart R P) (g : GeometricLie.Points Ω C.G)
    (n : rationalPoints C.G) :
    RationalLie.Space (C.rechart g).G ≃+ RationalLie.Space C.G where
  toFun X := n⁻¹ • (id X : RationalLie.Space C.G)
  invFun Y := n • Y
  left_inv X := smul_inv_smul (α := RationalLie.Space C.G) n X
  right_inv Y := inv_smul_smul n Y
  map_add' X Y := rationalAdjoint_add n⁻¹ X Y

/-- A rational move from a position of a chart to a position of a conjugate
chart induces, in every depth, an additive isomorphism of the two grades for
which the move is a grade embedding along the identity morphism. -/
theorem CarriesTo.exists_gradeEmbedding {C : Chart R P} {g : GeometricLie.Points Ω C.G}
    {t s : Transport R k} (ht : C.Realizes t) (hs : (C.rechart g).Realizes s)
    {v w : ToralPoint D ℚ} (hv : t.Position v) (hw : s.Position w) {n : rationalPoints C.G}
    (hn : C.CarriesTo g v w n) (f : C.Coordinates) (f' : (C.rechart g).Coordinates) :
    ∃ τ : ∀ d : ℚ, s.grade w d ≃+ t.grade v d,
      ∀ d : ℚ, GradeEmbedding f f' (𝟙 C.G) n (τ d).toAddMonoidHom := by
  have hφ (d : ℚ) (X : RationalLie.Space (C.rechart g).G) :
      C.rechartInvAdjoint g n X ∈ f.lattice v d ↔ X ∈ f'.lattice w d :=
    hn.inv_smul_mem_lattice_iff f f' d X
  obtain ⟨τ, hτ⟩ := f'.exists_gradeEquiv_of_lattice_iff hs ht hw hv f (C.rechartInvAdjoint g n) hφ
  have hid (Y : RationalLie.Space C.G) : Lie.targetMapLinear (𝟙 C.G) F Y = Y := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact Category.comp_id _
  have hl (d : ℚ) (X : RationalLie.Space C.G) :
      n⁻¹ • Lie.targetMapLinear (𝟙 C.G) F X ∈ f.lattice v d ↔ X ∈ f'.lattice w d := by
    rw [hid]
    exact hφ d X
  refine ⟨τ, fun d => ⟨hl d, fun X a ha => ?_⟩⟩
  · refine Eq.trans ?_ (hτ d X a ha)
    exact congrArg (f.leading v d) (Subtype.ext (by
      change n⁻¹ • Lie.targetMapLinear (𝟙 C.G) F X.val = n⁻¹ • (id X.val : RationalLie.Space C.G)
      rw [hid]
      rfl))

end Chart

end Langlands.Endoscopy.Weighted.Facet
