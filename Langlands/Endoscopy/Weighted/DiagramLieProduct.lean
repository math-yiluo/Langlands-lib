import Langlands.Endoscopy.Weighted.DiagramLieIndex

/-! # The symmetric Lie product on the second torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CentralProjection

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

/-- The root values needed to evaluate the symmetric product belong to
its individual root fields. -/
def InRootFields (Z : K ⊗[ℤ] G.Y) : Prop :=
  ∀ j : q.LieIndex, diagramToralPoint G K Z (G.datum.root j.val) ∈ R.rootField (q.index j)

local instance : Fintype q.LieIndex := Fintype.ofFinite _

/-- The symmetric product using the centralizer roots themselves. -/
def lieDeltaII (Z : K ⊗[ℤ] G.Y) (hz : q.InRootFields Z) : ℂ :=
  ∏ j : q.LieIndex, q.χ (q.index j)
    (⟨diagramToralPoint G K Z (G.datum.root j.val), hz j⟩ / (q.b (q.index j)).val)

/-- The last central coordinate contributes zero to every root. -/
theorem second_root (x : K ⊗[ℤ] B.Y) (y : DiagramCenter K H) (w w' : DiagramCenter K G)
    (j : G.I) : diagramToralPoint G K (diagramSecondCoordinates K C (x, y, w)) (G.datum.root j) =
      diagramToralPoint G K (diagramSecondCoordinates K C (x, y, w')) (G.datum.root j) := by
  have hz (z : DiagramCenter K G) :
      diagramToralPoint G K ((centralLattice G).subtype.baseChange K z) (G.datum.root j) = 0 := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | tmul k v =>
      change k * algebraMap ℤ K (G.datum.root' j v.val) = 0
      rw [DiagramCentersProof.mem_centralLattice.mp v.property j, map_zero, mul_zero]
  simp only [diagramSecondCoordinates, diagramCentralSum, LinearMap.coprod_apply,
    map_add, LinearMap.add_apply, hz]

variable [CharZero K] (ε : rationalPoints S.toGrp) (h : DiagramFolding C)
  (hc : HasDiagramCentralizerRoots C (R.point ε))
  [IsAffineHom S.toGrp.X.hom] (X : Additive (lieKernel S.toGrp F))

include h hc in
/-- Rescaling gives the value of the specified root in the chosen direction. -/
theorem lieValue_eq {i : R.Index} {j : G.I} (hij : R.Represents i j)
    (Z : K ⊗[ℤ] G.Y) (hx : ∀ χ, torusDifferential K S (R.coord χ) X =
      diagramToralPoint D' K (T.π.toIntLinearMap.baseChange K (C.g.baseChange K Z)) χ) :
    (R.lieValue ε X i : K) = diagramToralPoint G K Z (G.datum.root j) := by
  let o := R.orbit i
  let z := R.value ε i
  have he (y) : (o.length : ℤ) * diagramRestriction C o.α y = (o.scale z : ℤ) * G.datum.root' j y := by
    rcases hij with hs | hd
    · have hn : z ≠ -1 := by unfold z; rw [h.value_single ε hc i j hs]; norm_num
      rw [hs, DiagramRootOrbit.scale, ite_eq_right (fun hx => hn hx.1)]
    · obtain ⟨hv, hm⟩ := DiagramFolding.value_double ε hc i j hd
      have hd' : (o.scale z : ℤ) * 2 = (o.length : ℤ) := by
        rw [DiagramRootOrbit.scale, ite_eq_left ⟨hv, o.even_length hm⟩]
        exact_mod_cast Nat.div_mul_cancel (o.even_length hm)
      rw [hd, ← mul_assoc, hd']
  have hn : (o.scale z : K) ≠ 0 := by exact_mod_cast (o.scale_pos z).ne'
  change (R.rootField i).val (rootFieldDifferential K S (R.character i) X /
    (o.scale z : R.rootField i)) = _
  rw [map_div₀, map_natCast]
  change torusDifferential K S (R.coord o.χ) X / (o.scale z : K) = _
  rw [hx, o.differential_eq _ he, mul_div_cancel_left₀ _ hn]

variable {u : (K ⊗[ℤ] A.Y) ≃ₗ[K] K ⊗[ℤ] B.Y}
  {v : DiagramCenter K D' ≃ₗ[K] DiagramCenter K H × DiagramCenter K G}
  (hs : IsDiagramSplitting K C u v) (x : K ⊗[ℤ] A.Y) (y : DiagramCenter K D')
  (hx : ∀ χ, torusDifferential K S (R.coord χ) X =
      diagramToralPoint D' K (diagramFirstCoordinates K T (x, y)) χ) (w : DiagramCenter K G)

include h hc hs hx in
theorem lieValue_index (j : q.LieIndex) : (R.lieValue ε X (q.index j) : K) =
    diagramToralPoint G K (diagramSecondCoordinates K C (u x, (v y).1, w)) (G.datum.root j.val) := by
  rw [second_root _ _ _ (v y).2]
  exact lieValue_eq ε h hc X (q.represents j) _ fun χ => by rw [hs, hx]

include h hc hs hx in
theorem inRootFields : q.InRootFields (diagramSecondCoordinates K C (u x, (v y).1, w)) := by
  intro j
  rw [← q.lieValue_index ε h hc X hs x y hx w j]
  exact (R.lieValue ε X (q.index j)).property

include h hc hs hx in
/-- Remove inactive factors and asymmetric trivial characters, and
identify each surviving term with its Lie root value. -/
theorem lieDeltaII_eq
    (ha : ∀ σ α, ∃ β, ∀ y, diagramRestriction C α (R.act σ y) = diagramRestriction C β y)
    (ht : ∀ i, ¬R.Symmetric i → ∀ z, z ≠ 0 → q.χ i z = 1)
    (hne : q.lieProduct ε X ≠ 0) :
    q.lieDeltaII _ (q.inRootFields ε h hc X hs x y hx w) = q.lieProduct ε X := by
  classical
  unfold lieDeltaII lieProduct rootLinearProduct
  refine Fintype.prod_of_injective q.index (q.index_injective ε h hc) _ _ ?_ ?_
  · intro i hi
    rw [q.mem_index_iff ε h hc ha] at hi
    have hterm := Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i)
    by_cases hact : (q.factor i).active (R.value ε i)
    · rw [RootFactor.linear, ite_eq_left hact] at hterm ⊢
      apply ht i (fun he => hi ⟨hact, he⟩)
      intro he
      exact hterm (by rw [he, map_zero])
    · rw [RootFactor.linear, ite_eq_right hact]
  · intro j
    rw [RootFactor.linear, ite_eq_left (q.active ε h hc j)]
    apply congrArg (q.χ (q.index j))
    congr 1
    exact Subtype.ext (q.lieValue_index ε h hc X hs x y hx w j).symm

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
