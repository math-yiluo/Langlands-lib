import Langlands.Endoscopy.Weighted.DiagramLeviShift
import Langlands.Endoscopy.Weighted.DiagramInnerClassProof
import Langlands.Endoscopy.Weighted.StableToralClassProof
import Langlands.Endoscopy.Weighted.DiagramLieCoverProof
import Langlands.Endoscopy.Weighted.DiagramLeviCoverProof

/-! # Translating the covering Lie class by the ambient central parameter: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Nonstandard
  CentralProjection
open scoped _root_.CategoryTheory.MonObj TensorProduct

namespace DiagramLeviShiftProof

open DiagramInnerClassProof

section Lattice

variable {D : BasedDatum.{0,0,0}} {K : Type} [Field K]

/-- The scalar extended perfect pairing identifies cocharacters over `K`
with toral points. -/
theorem toralPoint_injective : Function.Injective (diagramToralPoint D K) := by
  classical
  let bX := Module.Free.chooseBasis ℤ D.X
  let eY : D.Y ≃ₗ[ℤ] Module.Dual ℤ D.X := D.datum.toLinearMap.flip.toPerfPair
  let bY := bX.dualBasis.map eY.symm
  have hpair : ∀ k i, D.datum.toLinearMap (bX k) (bY i) = if k = i then 1 else 0 := by
    intro k i
    have h1 : D.datum.toLinearMap (bX k) (bY i) = eY (bY i) (bX k) := by
      simp [eY]
    rw [h1]
    simp [bY, Finsupp.single_apply]
  let bK := Algebra.TensorProduct.basis K bY
  have key : diagramToralPoint D K = (bX.constr K).toLinearMap ∘ₗ bK.equivFun.toLinearMap := by
    refine bK.ext fun i => bX.ext fun k => ?_
    simp [bK, Algebra.TensorProduct.basis_apply, diagramToralPoint_tmul, hpair,
      Finsupp.single_apply, eq_comm]
  rw [key]
  exact (bK.equivFun.trans (bX.constr K)).injective

/-- The full Weyl group fixes a toral point killing every root. -/
theorem weylPoint_of_root {X : ToralPoint D K} (hX : ∀ i, X (D.datum.root i) = 0)
    {w : D.X ≃ₗ[ℤ] D.X} (hw : w ∈ leviWeyl D Set.univ) : weylPoint w X = X := by
  unfold leviWeyl at hw
  induction hw using Subgroup.closure_induction with
  | mem v hv =>
    obtain ⟨i, -, rfl⟩ := hv
    ext χ
    change X ((D.datum.reflection i).symm χ) = X χ
    rw [show (D.datum.reflection i).symm χ = D.datum.reflection i χ from rfl,
      RootPairing.reflection_apply, map_sub, map_smul, hX, smul_zero, sub_zero]
  | one => rfl
  | mul v v' _ _ hv hv' => rw [weylPoint_mul, hv', hv]
  | inv v _ hv =>
    calc weylPoint v⁻¹ X = weylPoint v⁻¹ (weylPoint v X) := by rw [hv]
      _ = X := by rw [← weylPoint_mul, inv_mul_cancel, weylPoint_one]

/-- The full Weyl orbit of a toral point killing every root is a single point. -/
theorem eq_of_orbit_eq {X Y : ToralPoint D K} (hY : ∀ i, Y (D.datum.root i) = 0)
    (h : toralOrbit Set.univ X = toralOrbit Set.univ Y) : X = Y := by
  obtain ⟨w, hw, hwY⟩ := toralOrbit_eq_iff.mp h.symm
  rw [← hwY]
  exact weylPoint_of_root hY hw

theorem weylPoint_toral (w : D.datum.Aut) (v : K ⊗[ℤ] D.Y) :
    weylPoint w.weightEquiv (diagramToralPoint D K v) =
      diagramToralPoint D K (w.coweightEquiv.symm.toLinearMap.baseChange K v) := by
  induction v using TensorProduct.inductionOn with
  | tmul c y =>
    ext χ
    simp only [weylPoint, LinearMap.comp_apply, LinearMap.baseChange_tmul,
      diagramToralPoint_tmul, LinearEquiv.coe_coe]
    have := RootPairing.Equiv.toLinearMap_weightEquiv w (w.weightEquiv.symm χ)
      (w.coweightEquiv.symm y)
    simp only [LinearEquiv.apply_symm_apply] at this
    rw [this]
  | add v v' hv hv' =>
    ext χ
    have h1 := congrArg (fun Z : ToralPoint D K => Z χ) hv
    have h2 := congrArg (fun Z : ToralPoint D K => Z χ) hv'
    simp only [weylPoint, LinearMap.comp_apply] at h1 h2 ⊢
    simp only [map_add, LinearMap.add_apply, h1, h2]

theorem comp_toral (s : K →ₗ[ℤ] K) (v : K ⊗[ℤ] D.Y) :
    s.comp (diagramToralPoint D K v) = diagramToralPoint D K (LinearMap.rTensor D.Y s v) := by
  induction v using TensorProduct.inductionOn with
  | tmul c y =>
    ext χ
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, diagramToralPoint_tmul]
    rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add v v' hv hv' =>
    ext χ
    have h1 := congrArg (fun Z : ToralPoint D K => Z χ) hv
    have h2 := congrArg (fun Z : ToralPoint D K => Z χ) hv'
    simp only [LinearMap.comp_apply] at h1 h2 ⊢
    simp only [map_add, LinearMap.add_apply, h1, h2]

end Lattice

section BaseChange

variable {K : Type} [Field K] {M N M' N' : Type*} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup M'] [AddCommGroup N']

theorem baseChange_comm {f : M' →ₗ[ℤ] N'} {g : M →ₗ[ℤ] M'} {h : N →ₗ[ℤ] N'} {k : M →ₗ[ℤ] N}
    (H : ∀ y, f (g y) = h (k y)) (v : K ⊗[ℤ] M) :
    f.baseChange K (g.baseChange K v) = h.baseChange K (k.baseChange K v) := by
  have : f ∘ₗ g = h ∘ₗ k := LinearMap.ext H
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, this, LinearMap.baseChange_comp,
    LinearMap.comp_apply]

theorem rTensor_baseChange (s : K →ₗ[ℤ] K) (f : M →ₗ[ℤ] N) (v : K ⊗[ℤ] M) :
    LinearMap.rTensor N s (f.baseChange K v) = f.baseChange K (LinearMap.rTensor M s v) := by
  induction v using TensorProduct.inductionOn with
  | tmul c y => simp [LinearMap.baseChange_tmul]
  | add v v' hv hv' => simp only [map_add, hv, hv']

end BaseChange

section Center

variable {D : BasedDatum.{0,0,0}} {K : Type} [Field K]

/-- A datum automorphism followed by a change of values, on central cocharacters. -/
def twist (b : D.datum.Aut) (s : K →ₗ[ℤ] K) (y : DiagramCenter K D) : DiagramCenter K D :=
  LinearMap.rTensor (centralLattice D) s ((diagramCenterAction D b).baseChange K y)

theorem changePoint_central (b : D.datum.Aut) (s : K →ₗ[ℤ] K) (y : DiagramCenter K D) :
    changePoint b.weightEquiv s
        (diagramToralPoint D K ((centralLattice D).subtype.baseChange K y)) =
      diagramToralPoint D K ((centralLattice D).subtype.baseChange K (twist b s y)) := by
  rw [changePoint, weylPoint_toral, comp_toral, twist, ← rTensor_baseChange,
    baseChange_comm (f := b.coweightEquiv.symm.toLinearMap) (g := (centralLattice D).subtype)
      (h := (centralLattice D).subtype) (k := diagramCenterAction D b) (fun _ => rfl) y]

end Center

section Central

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (_root_.AlgebraicGeometry.Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- A central toral point kills every root. -/
theorem centralVector_root (d : GaloisPinningData F K G) (y : DiagramCenter K (pinningDatum d))
    (i : (pinningDatum d).I) :
    diagramCentralVector d y ((pinningDatum d).datum.root i) = 0 :=
  diagramToralPoint_central i y

/-- A rational element determines the central coordinates of which it is a
rational realization, since central Weyl orbits are points. -/
theorem centralVector_eq {d : GaloisPinningData F K G} {y y' : DiagramCenter K (pinningDatum d)}
    {Z : Additive (lieKernel G F)} (h : IsDiagramCentralLie d y Z)
    (h' : IsDiagramCentralLie d y' Z) :
    diagramCentralVector d y = diagramCentralVector d y' :=
  eq_of_orbit_eq (centralVector_root d y') (StableToralClassProof.orbit_eq_of_mem d h.1 h'.1)

theorem central_congr {d : GaloisPinningData F K G} {y y' : DiagramCenter K (pinningDatum d)}
    {Z : Additive (lieKernel G F)} (hv : diagramCentralVector d y = diagramCentralVector d y')
    (h : IsDiagramCentralLie d y Z) : IsDiagramCentralLie d y' Z :=
  ⟨by rw [← hv]; exact h.1, h.2⟩

/-- Rational conjugation fixes a rational central element, since its
scalar extension is fixed by all geometric conjugations. -/
theorem adjoint_central [LocallyOfFiniteType G.X.hom] {d : GaloisPinningData F K G}
    {y : DiagramCenter K (pinningDatum d)} {Z : Additive (lieKernel G F)}
    (hZ : IsDiagramCentralLie d y Z) (r : Lie.AffinePoints G F) : adjoint G F r Z = Z := by
  apply Lie.lieKernelMapLinear_base_injective F K G
  rw [adjoint_naturality]
  exact hZ.2 _

theorem changePoint_centralVector (d : GaloisPinningData F K G)
    (b : (pinningDatum d).datum.Aut) (s : K →ₗ[ℤ] K) (y : DiagramCenter K (pinningDatum d)) :
    changePoint b.weightEquiv s (diagramCentralVector d y) = diagramCentralVector d (twist b s y) :=
  changePoint_central b s y

end Central

section Shift

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p n : DiagramPinned F K} {L : DiagramLieData m a h b g}
  {I : DiagramInnerData L p} (D : DiagramShiftData I n)

theorem subtype_center (y : DiagramCenter K g.datum) :
    (centralLattice n.datum).subtype.baseChange K (D.center.baseChange K y) =
      D.inner.toLinearMap.baseChange K ((centralLattice g.datum).subtype.baseChange K y) :=
  baseChange_comm D.central y

/-- The central vector of the transported coordinate is the transport of the
ambient central vector. -/
theorem centralVector_center (y : DiagramCenter K g.datum) :
    diagramCentralVector n.pin (D.center.baseChange K y) =
      diagramToralPoint n.datum K
        (D.inner.toLinearMap.baseChange K ((centralLattice g.datum).subtype.baseChange K y)) := by
  rw [diagramCentralVector, subtype_center]

theorem center_twist (σ : K ≃ₐ[F] K) (s : K →ₗ[ℤ] K) (y : DiagramCenter K g.datum) :
    D.center.baseChange K (twist (pinningStar g.pin σ).val s y) =
      twist (pinningStar n.pin σ).val s (D.center.baseChange K y) := by
  rw [twist, twist, ← rTensor_baseChange, baseChange_comm (D.star σ)]

/-- The transported central coordinate is fixed by the star action whenever
the ambient one is. -/
theorem fixed_center {w : DiagramCenter K g.datum}
    (hw : IsFixedToralClass g.pin (diagramCentralVector g.pin w)) :
    IsFixedToralClass n.pin (diagramCentralVector n.pin (D.center.baseChange K w)) := by
  intro σ X hX
  have hXc : X = diagramCentralVector n.pin (D.center.baseChange K w) :=
    eq_of_orbit_eq (centralVector_root n.pin _) hX
  rw [hXc]
  have hg := hw σ _ rfl
  rw [changePoint_centralVector] at hg
  have hg' := eq_of_orbit_eq (centralVector_root g.pin w) hg
  have hsub : (centralLattice g.datum).subtype.baseChange K
      (twist (pinningStar g.pin σ).val σ.toAddEquiv.toAddMonoidHom.toIntLinearMap w) =
      (centralLattice g.datum).subtype.baseChange K w :=
    toralPoint_injective hg'
  rw [changePoint_centralVector, ← center_twist, centralVector_center, centralVector_center,
    hsub]

/-- Every root of the inner Levi restricts from its specified ambient root. -/
theorem point_root (j : p.datum.I) (x : K ⊗[ℤ] g.datum.Y) :
    diagramToralPoint n.datum K (D.inner.toLinearMap.baseChange K x)
        (n.datum.datum.root (D.index j)) =
      diagramToralPoint g.datum K x (g.datum.datum.root (I.ambient j)) := by
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    rw [LinearMap.baseChange_tmul, diagramToralPoint_tmul, diagramToralPoint_tmul]
    have hy := D.roots j y
    simp only [RootPairing.root', LinearEquiv.coe_coe] at hy ⊢
    rw [hy]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- The point of `DiagramLeviCoverStatement` for the inner coordinates and the
transported central coordinate is the full transported toral point. -/
theorem liePoint_eq (u : K ⊗[ℤ] b.datum.Y) (v : DiagramCenter K h.datum)
    (w : DiagramCenter K g.datum) :
    diagramLiePoint p.pin n.pin (D.inner.toLinearMap.comp (L.C.e.comp I.inner.symm.toLinearMap))
        (((I.inner.toLinearMap.comp L.C.h.toLinearMap).baseChange K)
          (diagramBarredCoordinates K L.C (u, v)))
        (D.center.baseChange K w) = D.point u v w := by
  have he : (D.inner.toLinearMap.comp (L.C.e.comp I.inner.symm.toLinearMap)).comp
      (I.inner.toLinearMap.comp L.C.h.toLinearMap) =
      D.inner.toLinearMap.comp (L.C.e.comp L.C.h.toLinearMap) := by
    ext y
    simp
  have hx : ∀ z, (D.inner.toLinearMap.comp (L.C.e.comp I.inner.symm.toLinearMap)).baseChange K
      (((I.inner.toLinearMap.comp L.C.h.toLinearMap).baseChange K) z) =
      D.inner.toLinearMap.baseChange K (L.C.e.baseChange K (L.C.h.toLinearMap.baseChange K z)) := by
    intro z
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, he]
    simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
  rw [diagramLiePoint, DiagramShiftData.point, second_eq, map_add, map_add, hx,
    centralVector_center]

end Shift

/-- The central translation follows from the splitting of rational central
elements and the rational image formula in the Levi cover. -/
theorem diagramLeviShift_of (hLie : DiagramLieCoverStatement)
    (hLevi : DiagramLeviCoverStatement) : DiagramLeviShiftStatement := by
  intro F K _ _ _ _ _ m a h b g p n L I D u v w hreg Zbar hZbar U V hU
  have hregn : ToralRegular (D.point u v w) := by
    intro i
    obtain ⟨j, rfl⟩ := D.index.surjective i
    change diagramToralPoint n.datum K
      (D.inner.toLinearMap.baseChange K (diagramSecondCoordinates K L.C (u, v, w)))
      (n.datum.datum.root (D.index j)) ≠ 0
    rw [point_root]
    exact hreg (I.ambient j)
  obtain ⟨hpoint, -, -, hUc⟩ := (diagramInnerClass I).2.2 u v w hreg
  obtain ⟨-, hclass, -, -⟩ := hUc hU
  obtain ⟨hF, -, himage⟩ := hLevi D.f D.cover
  have hfixn := fixed_center D (StableToralClassProof.fixed_of_mem g.pin hZbar.1)
  obtain ⟨Z₀, hZ₀, huniq⟩ := ((hLie n.pin).1 (D.center.baseChange K w)).mp hfixn
  have hcentral : ∀ Z, D.Transports Zbar Z →
      IsDiagramCentralLie n.pin (D.center.baseChange K w) Z := by
    rintro Z ⟨w', hw', hZ⟩
    have hsub : (centralLattice g.datum).subtype.baseChange K w' =
        (centralLattice g.datum).subtype.baseChange K w :=
      toralPoint_injective (centralVector_eq hw' hZbar)
    refine central_congr ?_ hZ
    rw [centralVector_center, centralVector_center, hsub]
  refine ⟨hregn, ⟨Z₀, ⟨w, hZbar, hZ₀⟩, fun Z hZ => huniq Z (hcentral Z hZ)⟩, fun Z hZ => ?_⟩
  have hZc := hcentral Z hZ
  have hV : V = D.shift Z '' I.classOf U := by
    show stableToralClass n.pin (D.point u v w) =
      D.shift Z '' I.classOf (stableToralClass h.pin (L.barredPoint u v))
    rw [hclass, hpoint, ← liePoint_eq D u v w]
    exact himage _ D.torus _ _ Z hZc
  have hinj : Function.Injective (D.shift Z) := by
    intro X X' hX
    exact hF.1 (add_right_cancel hX)
  refine ⟨hZc, ?_, fun Y hY Y' => ((stableToralClassRational n.pin _ hregn).2.2 Y hY).1 Y', ?_⟩
  · rw [hV]
    exact (Set.injOn_of_injective hinj).bijOn_image
  · have hiff : ∀ ρ' : Lie.AffinePoints n.group F →* Module.End F p.lie,
        (∀ r X, D.shift Z (ρ' r X) = adjoint n.group F r (D.shift Z X)) ↔
          ∀ r X, Lie.targetMapLinear D.f F (ρ' r X) =
            adjoint n.group F r (Lie.targetMapLinear D.f F X) := by
      intro ρ'
      refine forall_congr' fun r => forall_congr' fun X => ?_
      simp only [DiagramShiftData.shift, map_add, adjoint_central hZc r, add_left_inj]
    exact (existsUnique_congr hiff).mpr hF.2

end DiagramLeviShiftProof

/-- The covering Lie class of the inner Levi is the ambient central
translate of the class of the Levi preimage, equivariantly for rational
conjugation. -/
theorem diagramLeviShift : DiagramLeviShiftStatement :=
  DiagramLeviShiftProof.diagramLeviShift_of diagramLieCover diagramLeviCover

end Langlands.Endoscopy.Weighted
