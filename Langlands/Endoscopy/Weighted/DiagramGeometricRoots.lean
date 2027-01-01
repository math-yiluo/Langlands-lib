import Langlands.Endoscopy.Weighted.DiagramGeometricProduct
import Langlands.Endoscopy.Weighted.DiagramLieProduct
import Langlands.Endoscopy.Weighted.DiagramLieCoverLattice

/-! # Centralizer roots for a geometric shift -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.DiagramRootChart.RootShift
open GroupScheme GaloisPointComparison Nonstandard CentralProjection Multiplicative
open private DiagramFolding.sq_ne from Langlands.Endoscopy.Weighted.DiagramFolding

variable {D M E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D M E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [NormedField K] [Algebra F K] [Field Ω] [Algebra K Ω]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}
  {g : rationalPoints S.toGrp} {v : R.RootShift g} {e : M.X →+ Additive Ωˣ}

/-- The geometric centralizer test, the coroot formulas and compatibility
of the individual torsion values with the geometric coordinates. -/
structure Centralizer (v : R.RootShift g) (e : M.X →+ Additive Ωˣ) : Prop where
  folding : DiagramFolding C
  roots : HasDiagramCentralizerRoots C e
  image : ∀ i, algebraMap K Ω (v.torsion i : K) = (e (R.orbit i).χ).toMul

namespace Centralizer
variable (c : v.Centralizer e)
include c

private theorem witness (j : G.I) :
    ∃ β ψ, IsDiagramNorm T β ψ ∧ ((e ψ).toMul : Ω) = diagramRootSign C Ω β ∧
      diagramRestriction C β = G.datum.root' j := by
  have hj : G.datum.root' j ∈ Set.range G.datum.root' := ⟨j, rfl⟩
  rw [c.roots] at hj
  obtain ⟨β, ⟨ψ, hψ, hv⟩, he⟩ := hj
  exact ⟨β, ψ, hψ, hv, he⟩

theorem single (i : R.Index) (j : G.I)
    (hs : ∀ y, G.datum.root' j y = diagramRestriction C (R.orbit i).α y) :
    v.torsion i = 1 := by
  obtain ⟨β, ψ, hψ, hv, he⟩ := c.witness j
  have hb (y) : diagramRestriction C β y = diagramRestriction C (R.orbit i).α y := by rw [he, hs]
  have hh : ¬ DiagramHasHalfRoot C β := by
    rintro ⟨α, hα⟩
    exact (R.orbit i).indivisible ⟨α, fun y => (hb y).symm.trans (hα y)⟩
  have hn := (hψ.eq_iff C (R.orbit i).norm).mpr
    (fun y => by rw [c.folding.period _ _ hb, hb]; rfl)
  apply Subtype.ext
  apply (algebraMap K Ω).injective
  rw [c.image, ← hn, hv]
  simp [diagramRootSign, hh]

theorem double (i : R.Index) (j : G.I)
    (hd : ∀ y, G.datum.root' j y = 2 * diagramRestriction C (R.orbit i).α y) :
    v.torsion i = -1 ∧ (R.orbit i).Multipliable := by
  obtain ⟨β, ψ, hψ, hv, he⟩ := c.witness j
  have hb (y) : diagramRestriction C β y = 2 * diagramRestriction C (R.orbit i).α y := by rw [he, hd]
  have hh : DiagramHasHalfRoot C β := ⟨_, hb⟩
  refine ⟨Subtype.ext ((algebraMap K Ω).injective ?_), β, hb⟩
  rw [c.image, (R.orbit i).norm_double hb hψ, hv]
  simp [diagramRootSign, hh]

variable [CharZero K] (q : DiagramTransferRoots R)

theorem active_iff {i : R.Index} {j : G.I} (hij : R.Represents i j) :
    (q.factor i).active (v.torsion i) ↔ (q.s (C.g (G.datum.coroot j))).toMul ≠ 1 := by
  classical
  have hn : (-1 : R.rootField i) ≠ 1 := by norm_num
  rw [(R.orbit i).active_iff q.s (q.factor i) rfl]
  rcases hij with hs | hd
  · rw [c.single i j hs, c.folding.single (R.orbit i) j hs, map_nsmul, toMul_nsmul]
    change _ ↔ (R.orbit i).dualNorm q.s ^ _ ≠ 1
    by_cases hm : (R.orbit i).Multipliable <;> simp [hm, hn.symm, DiagramFolding.sq_ne]
  · obtain ⟨hv, hm⟩ := c.double i j hd
    rw [hv, c.folding.double (R.orbit i) j hd]
    change _ ↔ (R.orbit i).dualNorm q.s ≠ 1
    simp [hm]

theorem unique {i : R.Index} {j k : G.I} (hj : R.Represents i j) (hk : R.Represents i k) :
    j = k := by
  have hn : (-1 : R.rootField i) ≠ 1 := by norm_num
  apply G.datum.root.injective
  apply (LinearMap.IsPerfPair.bijective_left G.datum.toLinearMap).injective
  change G.datum.root' j = G.datum.root' k
  ext y
  rcases hj with hj | hj <;> rcases hk with hk | hk
  · rw [hj, hk]
  · exact (hn ((c.double i k hk).1.symm.trans (c.single i j hj))).elim
  · exact (hn ((c.double i j hj).1.symm.trans (c.single i k hk))).elim
  · rw [hj, hk]

theorem active (j : q.LieIndex) : (q.factor (q.index j)).active (v.torsion (q.index j)) :=
  (c.active_iff q (q.represents j)).mpr j.property.1

theorem index_injective : Function.Injective q.index := by
  intro j k he
  apply Subtype.ext
  have hj := q.represents j
  rw [he] at hj
  exact c.unique hj (q.represents k)

theorem mem_index_iff
    (ha : ∀ σ α, ∃ β, ∀ y, diagramRestriction C α (R.act σ y) = diagramRestriction C β y)
    (i : R.Index) : i ∈ Set.range q.index ↔ (q.factor i).active (v.torsion i) ∧ R.Symmetric i := by
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨c.active q j, q.symmetric j⟩
  · rintro ⟨hact, hsym⟩
    have hex : ∃ j, R.Represents i j := by
      rcases (R.orbit i).active_root c.roots R.norms q.s
          ((algebraMap K Ω).comp (R.rootField i).val.toRingHom)
          (z := v.torsion i) (c.image i) (q.factor i) rfl hact with
          ⟨_, j, hj⟩ | ⟨_, j, hj⟩
      · exact ⟨j, Or.inl fun y => by rw [hj]⟩
      · exact ⟨j, Or.inr fun y => by rw [hj, LinearMap.smul_apply, two_smul, two_mul]⟩
    obtain ⟨j, hj⟩ := hex
    let k : q.LieIndex :=
      ⟨j, (c.active_iff q hj).mp hact, (R.symmetric_iff hj).mp hsym, i, hj⟩
    exact ⟨k, R.cover_unique ha (q.represents k).covers hj.covers⟩

variable [IsAffineHom S.toGrp.X.hom] (X : Additive (lieKernel S.toGrp F))

theorem lieValue_eq {i : R.Index} {j : G.I} (hij : R.Represents i j)
    (Z : Ω ⊗[ℤ] G.Y) (hx : ∀ χ, algebraMap K Ω (torusDifferential K S (R.coord χ) X) =
      diagramToralPoint M Ω (T.π.toIntLinearMap.baseChange Ω (C.g.baseChange Ω Z)) χ) :
    algebraMap K Ω (v.lieValue X i : K) = diagramToralPoint G Ω Z (G.datum.root j) := by
  let o := R.orbit i
  let z := v.torsion i
  have he (y) : (o.length : ℤ) * diagramRestriction C o.α y = (o.scale z : ℤ) * G.datum.root' j y := by
    rcases hij with hs | hd
    · have hn : z ≠ -1 := by unfold z; rw [c.single i j hs]; norm_num
      rw [hs, DiagramRootOrbit.scale, ite_eq_right (fun hx => hn hx.1)]
    · obtain ⟨hv, hm⟩ := c.double i j hd
      have hd' : (o.scale z : ℤ) * 2 = (o.length : ℤ) := by
        rw [DiagramRootOrbit.scale, ite_eq_left ⟨hv, o.even_length hm⟩]
        exact_mod_cast Nat.div_mul_cancel (o.even_length hm)
      rw [hd, ← mul_assoc, hd']
  have hn : (o.scale z : Ω) ≠ 0 := by
    rw [← map_natCast (algebraMap K Ω), map_ne_zero_iff _ (algebraMap K Ω).injective]
    exact_mod_cast (o.scale_pos z).ne'
  change algebraMap K Ω ((R.rootField i).val (rootFieldDifferential K S (R.character i) X /
    (o.scale z : R.rootField i))) = _
  rw [map_div₀, map_natCast, map_div₀, map_natCast]
  change algebraMap K Ω (torusDifferential K S (R.coord o.χ) X) / (o.scale z : Ω) = _
  rw [hx, o.differential_eq _ he, mul_div_cancel_left₀ _ hn]

theorem lieValue_split {i : R.Index} {j : G.I} (hij : R.Represents i j)
    {u : (Ω ⊗[ℤ] A.Y) ≃ₗ[Ω] Ω ⊗[ℤ] B.Y}
    {z : DiagramCenter Ω M ≃ₗ[Ω] DiagramCenter Ω H × DiagramCenter Ω G}
    (hs : IsDiagramSplitting Ω C u z) (x : Ω ⊗[ℤ] A.Y) (y : DiagramCenter Ω M)
    (hx : ∀ χ, algebraMap K Ω (torusDifferential K S (R.coord χ) X) =
      diagramToralPoint M Ω (diagramFirstCoordinates Ω T (x, y)) χ)
    (w : DiagramCenter Ω G) :
    algebraMap K Ω (v.lieValue X i : K) = diagramToralPoint G Ω
      (diagramSecondCoordinates Ω C (u x, (z y).1, w)) (G.datum.root j) := by
  have he := c.lieValue_eq X hij (diagramSecondCoordinates Ω C (u x, z y))
    (fun χ => by rw [hs, hx])
  rw [he]
  simp only [diagramSecondCoordinates, diagramCentralSum, LinearMap.coprod_apply,
    map_add, LinearMap.add_apply, DiagramLieCoverLattice.toral_central_root]

local instance : Fintype q.LieIndex := Fintype.ofFinite _

theorem product_eq
    (ha : ∀ σ α, ∃ β, ∀ y, diagramRestriction C α (R.act σ y) = diagramRestriction C β y)
    (ht : ∀ i, ¬R.Symmetric i → ∀ z, z ≠ 0 → q.χ i z = 1)
    (hne : v.lieProduct q X ≠ 0) :
    (∏ j : q.LieIndex, q.χ (q.index j) (v.lieValue X (q.index j) / (q.b (q.index j)).val)) =
      v.lieProduct q X := by
  classical
  unfold lieProduct rootLinearProduct
  refine Fintype.prod_of_injective q.index (c.index_injective q) _ _ ?_ ?_
  · intro i hi
    rw [c.mem_index_iff q ha] at hi
    have hterm := Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i)
    by_cases hact : (q.factor i).active (v.torsion i)
    · rw [RootFactor.linear, ite_eq_left hact] at hterm ⊢
      apply ht i (fun he => hi ⟨hact, he⟩)
      intro he
      exact hterm (by rw [he, map_zero])
    · rw [RootFactor.linear, ite_eq_right hact]
  · intro j
    rw [RootFactor.linear, ite_eq_left (c.active q j)]
    rfl

end Centralizer
end Langlands.Endoscopy.Weighted.DiagramRootChart.RootShift
