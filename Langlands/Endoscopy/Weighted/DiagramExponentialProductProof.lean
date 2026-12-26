import Langlands.Endoscopy.Weighted.DiagramExponentialProduct
import Langlands.Endoscopy.Weighted.DiagramGeometricClassProof
import Langlands.Endoscopy.Weighted.DiagramCentersProof
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.Endoscopy.Weighted.DiagramIsogenyExpProof
import Langlands.Endoscopy.Weighted.DiagramGeometricExpProof

/-! # The two exponential products in a compact diagram

`DiagramExponentialProductProof.reduction` derives
`DiagramExponentialProductStatement` from `DiagramIsogenyExpStatement` and
`DiagramGeometricExpStatement`; `diagramExponentialProduct` applies it to
`diagramIsogenyExp` and `diagramGeometricExp`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison DiagramReferenceCoordinates DiagramUnramifiedCharts
open scoped GeometricLie

namespace DiagramExponentialProductProof

universe u v

section Generic

variable {R : CommRingCat.{u}} {G H K : GroupScheme (Spec R)}

theorem affinePointsTarget_comp (f : G ⟶ H) (g : H ⟶ K) (A : CommAlgCat.{u} R)
    (x : G.affinePoints A) :
    G.affinePointsTarget (f ≫ g) A x = H.affinePointsTarget g A (G.affinePointsTarget f A x) := by
  simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]

theorem map_comp (f : G ⟶ H) (g : H ⟶ K) (x : rationalPoints G) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

theorem map_id (x : rationalPoints G) : rationalPoints.map (𝟙 G) x = x := by
  simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom K.X.hom]

theorem targetMapLinear_comp_apply (f : G ⟶ H) (g : H ⟶ K) (A : Type u) [CommRing A]
    [Algebra R A] (x : Additive (lieKernel G A)) :
    Lie.targetMapLinear (f ≫ g) A x = Lie.targetMapLinear g A (Lie.targetMapLinear f A x) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change x.toMul.val ≫ (f ≫ g).hom.hom = (x.toMul.val ≫ f.hom.hom) ≫ g.hom.hom
  simp only [Grp.comp_hom_hom, Category.assoc]

theorem targetMapLinear_id_apply (A : Type u) [CommRing A] [Algebra R A]
    (x : Additive (lieKernel G A)) : Lie.targetMapLinear (𝟙 G) A x = x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change x.toMul.val ≫ (𝟙 G : G ⟶ G).hom.hom = x.toMul.val
  simp only [Grp.id_hom_hom, Category.comp_id]

end Generic

section Field

variable {F : Type u} [Field F]

/-- `twistRationalMap` is natural for morphisms of group schemes. -/
theorem twistRationalMap_natural {G G' : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ G') (x : rationalPoints G) :
    twistRationalMap F G' (rationalPoints.map f x) =
      G.affinePointsTarget f (CommAlgCat.of F (SeparableClosure F)) (twistRationalMap F G x) := by
  change GaloisPoint.extend F (SeparableClosure F) G'
    (rationalCoeffEquiv F G' (rationalPoints.map f x)) = _
  rw [rationalCoeffEquiv_map]
  exact DFunLike.congr_fun (G.affinePointsTarget_naturality f
    (CommAlgCat.ofHom (Algebra.ofId F (SeparableClosure F)))) _

/-- The neutral fixed group is fixed. -/
theorem connectedFixed_comp_eq {G D : GroupScheme (Spec (CommRingCat.of F))} {α : Aut G}
    {i : D ⟶ G} (hi : IsConnectedFixed α i) : i ≫ α.asIso.hom = i := by
  obtain ⟨-, C, g, j, ⟨-, hrange⟩, -, hj⟩ := hi
  have hg : g ≫ α.asIso.hom = g :=
    (range_le_endomorphismFixedSubgroup_iff α.asIso.hom g).mp hrange.le
  rw [← hj, Category.assoc, hg]

end Field

/-- Character values of geometric torus points are multiplicative. -/
theorem diagramGeometricValue_mul {F : Type} [Field F] (K : Type) [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (s t : affinePoints T.toGrp (CommAlgCat.of F K))
    (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :
    ((diagramGeometricValue K T (s * t) χ).toMul : K) =
      (diagramGeometricValue K T s χ).toMul * (diagramGeometricValue K T t χ).toMul := by
  unfold diagramGeometricValue
  rw [map_mul, map_mul]
  exact congrArg Units.val (CocharacterDatum.characterValue_mul χ _ _)

/-- Conjugating back a conjugated product whose second factor commutes with the
conjugating element. -/
theorem conj_product {G : Type*} [Group G] {g u e k : G} (hk : e * k * e⁻¹ = k)
    (hg : g = u * e) : g = MulAut.conj k⁻¹ (k * u * k⁻¹ * e) := by
  have hek : k⁻¹ * e * k = e := by
    calc k⁻¹ * e * k = k⁻¹ * (e * k * e⁻¹) * e := by group
      _ = e := by rw [hk]; group
  rw [MulAut.conj_apply, hg]
  calc u * e = u * (k⁻¹ * e * k) := by rw [hek]
    _ = k⁻¹ * (k * u * k⁻¹ * e) * k⁻¹⁻¹ := by group

/-- Every vector of the cocharacter space has simply connected and central coordinates. -/
theorem exists_firstCoordinates {F : Type} [Field F] [CharZero F]
    {m a h b g : DiagramPinned F (SeparableClosure F)}
    (L : DiagramLieData m a h b g) (v : SeparableClosure F ⊗[ℤ] m.datum.Y) :
    ∃ x y, diagramFirstCoordinates (SeparableClosure F) L.T (x, y) = v := by
  have hs := (diagramCenters L.T L.P L.C L.first L.second (SeparableClosure F)).1.2
  obtain ⟨⟨x, y⟩, hxy⟩ := hs v
  exact ⟨x, y, hxy⟩

attribute [local instance] affineSource affineTarget affineFixed affineEndo affineGroup

set_option maxHeartbeats 1600000 in
/-- The exponential products follow from the isogeny transport of the rational
logarithm (`DiagramIsogenyExpStatement`) and the functoriality of geometric
exponential pairs (`DiagramGeometricExpStatement`). -/
theorem reduction (hiso : DiagramIsogenyExpStatement) (hgeo : DiagramGeometricExpStatement.{0}) :
    DiagramExponentialProductStatement.{v} := by
  intro F _ _ _ _ _ D Z X B O ε Q m a h b g p n L C P U I S A R _ gamma u₀ hγ J
  have : IsAffineHom J.R.toGrp.X.hom :=
    J.maximal.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have hb : IsMaximalTorus Q.pair.b := Q.pair.splitB.1
  have hrq : P.R.r ≫ Q.torus.w ≫ Q.pair.π = CommGroupScheme.groupHom (P.n • 𝟙 Q.pair.B) :=
    P.R.right
  obtain ⟨⟨r, c₀, hconj⟩, hlog⟩ := hiso J.j Q.pair.b (Q.torus.w ≫ Q.pair.π) P.R.r P.n
    Q.pair.redE J.maximal hb Q.torus.maximal.1 P.quotient.positive P.tame hrq J.bound
  obtain ⟨Yr, -, -, hnil, hexp, htor⟩ := hlog J.u J.top
  obtain ⟨X₀, t, hX₀, ht, -, ⟨f, hf0, hf⟩, Z₀, a₀, hZ, -, ha₀, hZpair⟩ := htor r c₀ hconj
  -- simply connected and central coordinates of the torus vector
  have hv := exists_firstCoordinates L (R.tangent.symm X₀)
  obtain ⟨x, y, hxy⟩ := hv
  have hX : R.tangent (diagramFirstCoordinates (SeparableClosure F) L.T (x, y)) = X₀ :=
    (congrArg R.tangent hxy).trans (R.tangent.apply_symm_apply X₀)
  have h1 : R.inverse.symm Z₀ = X₀ := (LinearMap.congr_fun R.forward Z₀).trans hZ
  have hZ₀ : R.inverse X₀ = Z₀ :=
    (congrArg R.inverse h1).symm.trans (R.inverse.apply_symm_apply Z₀)
  -- the rational logarithm in the pinned group
  have hnat := (exponentialNaturality F m.group).1 Q.pair.E A.left.inv
  have hY : Lie.targetMapLinear A.left.hom F (Lie.targetMapLinear A.left.inv F
      (Lie.targetMapLinear J.j F Yr)) = Lie.targetMapLinear J.j F Yr := by
    rw [← targetMapLinear_comp_apply, Iso.inv_hom_id, targetMapLinear_id_apply]
  have hu : rationalPoints.map A.left.hom (rationalPoints.map A.left.inv
      (rationalPoints.map J.j J.u)) = rationalPoints.map J.j J.u := by
    rw [← map_comp, Iso.inv_hom_id, map_id]
  have hdisp : twistRationalMap F D.H (rationalPoints.map (A.left.hom ≫ Q.pair.k)
      (rationalPoints.map A.left.inv (rationalPoints.map J.j J.u))) = u₀ := by
    rw [map_comp, hu, ← map_comp]
    exact J.unipotent
  have hrep : r • lieKernelMapLinear Q.pair.E (Algebra.ofId F (SeparableClosure F))
      (Lie.targetMapLinear A.left.hom F (Lie.targetMapLinear A.left.inv F
        (Lie.targetMapLinear J.j F Yr))) = sourceVector (L := L) R x y := by
    rw [hY]
    exact hX₀.trans (congrArg (Lie.targetMapLinear Q.pair.b (SeparableClosure F)) hX.symm)
  -- the endoscopic product
  have hkr : ε * Q.pair.E.affinePointsTarget Q.pair.k (CommAlgCat.of F (SeparableClosure F)) r *
      ε⁻¹ = Q.pair.E.affinePointsTarget Q.pair.k (CommAlgCat.of F (SeparableClosure F)) r := by
    rw [← Q.pair.acts, ← affinePointsTarget_comp, connectedFixed_comp_eq Q.pair.neutral]
  have hbk : affinePointsTarget Q.pair.B.toGrp (Q.pair.b ≫ Q.pair.k)
      (CommAlgCat.of F (SeparableClosure F)) t =
      Q.pair.E.affinePointsTarget Q.pair.k (CommAlgCat.of F (SeparableClosure F)) r * u₀ *
        (Q.pair.E.affinePointsTarget Q.pair.k (CommAlgCat.of F (SeparableClosure F)) r)⁻¹ := by
    rw [affinePointsTarget_comp, ← ht, MulAut.conj_apply, map_mul, map_mul, map_inv,
      ← twistRationalMap_natural, ← map_comp, J.unipotent]
  have hprod : gamma = MulAut.conj
      (Q.pair.E.affinePointsTarget Q.pair.k (CommAlgCat.of F (SeparableClosure F)) r)⁻¹
      (affinePointsTarget Q.pair.B.toGrp (Q.pair.b ≫ Q.pair.k)
        (CommAlgCat.of F (SeparableClosure F))
        (affinePointsTarget Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.π)
          (CommAlgCat.of F (SeparableClosure F)) a₀ * Q.pair.e)) := by
    rw [map_mul, Q.pair.epsilon, ha₀, hbk]
    exact conj_product hkr hγ
  -- the character values
  have hchar : ∀ χ, ((DiagramUnramifiedAlignment.values (L := L) R
      (affinePointsTarget Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.π)
        (CommAlgCat.of F (SeparableClosure F)) a₀ * Q.pair.e) χ).toMul : SeparableClosure F) =
      ((DiagramUnramifiedAlignment.values (L := L) R Q.pair.e χ).toMul : SeparableClosure F) *
        f (L.sourcePoint x y χ) := by
    intro χ
    change ((diagramGeometricValue (SeparableClosure F) Q.pair.B (_ * Q.pair.e)
      (R.endoChar χ)).toMul : SeparableClosure F) =
      (diagramGeometricValue (SeparableClosure F) Q.pair.B Q.pair.e (R.endoChar χ)).toMul *
        f (L.sourcePoint x y χ)
    rw [diagramGeometricValue_mul, ha₀, mul_comm, hf, ← hX, R.evalB]
    rfl
  -- the exponential in the original group
  have hlft : LocallyOfFiniteType D.G.X.hom := by
    let := D.redG.smooth
    infer_instance
  have hexpo : DiagramExpPair D.G (targetVector (L := L) R x y)
      (affinePointsTarget Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.s)
        (CommAlgCat.of F (SeparableClosure F)) a₀) := by
    have h2 := (hgeo D.G hlft).2.1 Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.s) Z₀ a₀ hZpair
    unfold targetVector
    rw [hX, hZ₀]
    exact h2
  have hcent : affinePointsTarget Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.s)
      (CommAlgCat.of F (SeparableClosure F)) a₀ ∈ Q.point.twist.N :=
    MonoidHom.mem_range.mpr ⟨affinePointsTarget _ Q.torus.a
      (CommAlgCat.of F (SeparableClosure F)) a₀, by
        rw [← affinePointsTarget_comp, Q.torus.square]⟩
  -- the geometric class of the matching twisted element
  have hcomm : IsMulCommutative (Subgroup.centralizer
      ({gamma} : Set (D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))))) := by
    rw [J.centralizer]
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨a, x', rfl⟩ := a
    obtain ⟨b, y', rfl⟩ := b
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← map_mul, mul_comm x' y']
  have hproj : affinePointsTarget Q.pair.S.toGrp Q.pair.π (CommAlgCat.of F (SeparableClosure F))
      (affinePointsTarget Q.torus.W.toGrp Q.torus.w (CommAlgCat.of F (SeparableClosure F)) a₀) *
        Q.pair.e = affinePointsTarget Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.π)
          (CommAlgCat.of F (SeparableClosure F)) a₀ * Q.pair.e := by
    rw [← affinePointsTarget_comp]
  have hmatch := (((diagramGeometricClass.{0, v} O gamma hcomm).2 Q _ _ hprod).2
    (affinePointsTarget Q.torus.W.toGrp Q.torus.w (CommAlgCat.of F (SeparableClosure F)) a₀)
    hproj).1
  rw [← affinePointsTarget_comp] at hmatch
  exact ⟨{
    Y := Lie.targetMapLinear A.left.inv F (Lie.targetMapLinear J.j F Yr)
    u := rationalPoints.map A.left.inv (rationalPoints.map J.j J.u)
    nilpotent := hnat.1 _ hnil
    logarithm := hnat.2.1 _ _ hexp
    displacement := hdisp
    x := x
    y := y
    r := r
    represents := hrep
    a₀ := a₀
    c := affinePointsTarget Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.π)
      (CommAlgCat.of F (SeparableClosure F)) a₀ * Q.pair.e
    projection := rfl
    product := hprod
    characters := ⟨f, hf0, hchar⟩
    exponential := hexpo
    centralizer := hcent
    matching := hmatch }⟩

end DiagramExponentialProductProof

universe v

/-- A compact torus with its exponential bound gives simultaneous coordinates for the
rational logarithm, the endoscopic product and the exponential lift. -/
theorem diagramExponentialProduct : DiagramExponentialProductStatement.{v} :=
  DiagramExponentialProductProof.reduction diagramIsogenyExp diagramGeometricExp

end Langlands.Endoscopy.Weighted
