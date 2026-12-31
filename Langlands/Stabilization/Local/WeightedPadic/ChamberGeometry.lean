import Langlands.Stabilization.Local.WeightedPadic.WallDirections
import Langlands.Stabilization.Local.WeightedPadic.ChamberSystem
import Langlands.Stabilization.Local.WeightedPadic.SemistandardCompactProof

/-! # Assembly of a chamber system from an apartment and wall Levis -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe b

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {B : Type b} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {R : Finset B} {a : Submodule ℝ B}
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The Levi of a common wall, its relation to the two ambient inclusions,
and its height test for membership in the normal line. -/
structure ChamberWall (D : ChamberFrame L R a) (i : S.toGrp ⟶ X.G) (t : S.toGrp ⟶ M.G)
    (f : B →ₗ[ℝ] V S) (P Q : ↥(parabolics R a)) (v : a) (ξ : cocharacterLattice S) where
  ζ : cocharacterLattice S
  signs : RealizesRootSet i f (P.val ∩ Q.val) ζ
  H : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffineHom H.X.hom]
  j : H ⟶ X.G
  l : M.G ⟶ H
  s : S.toGrp ⟶ H
  wallLevi : (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy j
  chamberLevi : (Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ s)).IsRepresentedBy l
  inclusion : l ≫ j = L.L.levi ≫ L.L.incl
  torus : t ≫ l = s
  ambient : s ≫ j = i
  σ : S ≅ S
  eH : H ≅ H
  n : rationalPoints M.G
  action : s ≫ eH.hom = CommGroupScheme.groupHom σ.hom ≫ s
  correction : t ≫ M.α.hom ≫ (M.G.innerIso n).hom = CommGroupScheme.groupHom σ.hom ≫ t
  fixed : cocharacterLattice.congr σ ξ = ξ
  line : ∀ m, localHeight H (rationalPoints.map l m) = 1 → D.height m ∈ ℝ ∙ v

attribute [instance] ChamberWall.affine

/-- Apartment and parabolic data independent of a choice of compact subgroup. -/
structure ChamberGeometry (D : ChamberFrame L R a) (i : S.toGrp ⟶ X.G) (t : S.toGrp ⟶ M.G)
    (f : B →ₗ[ℝ] V S) where
  maximal : IsMaximalSplitTorus i
  leviMaximal : IsMaximalSplitTorus t
  image : ApartmentRootImage i f R
  pair : ∀ (χ : Weighted.FixedCharacter M.α) (x : a),
    D.pair χ x = eval S (rationalCharacters.equivCharacterLattice S (characterRestrict t χ.val))
      (f x.val)
  base : ↥(parabolics R a)
  P : ↥(parabolics R a) → SchemeParabolic X M (L.L.levi ≫ L.L.incl) L.L.z
  baseRadical : (P base).points = L.L.chart.U
  distinct : Function.Injective fun S => (P S).points
  covers : ∀ J : LeviCoordinates X.α M.α, J.chart.i = L.L.chart.i →
    J.chart.j = L.L.chart.j → ∃ S, ∃ e : (P S).P ≅ J.P, e.hom ≫ J.incl = (P S).incl
  chambers : ∀ S : ↥(parabolics R a), ∃ m ∈ Subgroup.center (rationalPoints M.G),
    rationalPoints.mapEquiv M.α m = m ∧
      IsRegular R a (D.height m).val ∧ posSet R (D.height m).val = S.val
  contracts : ∀ m ∈ Subgroup.center (rationalPoints M.G), rationalPoints.mapEquiv M.α m = m →
    IsRegular R a (D.height m).val → ∀ S : ↥(parabolics R a), posSet R (D.height m).val = S.val →
      ∀ u, u ∈ (P S).points ↔
        Tendsto (fun n : ℕ => (L.L.chart.i m)⁻¹ ^ n * u * (L.L.chart.i m) ^ n) atTop (𝓝 1)
  ξ : ↥(parabolics R a) → cocharacterLattice S
  signs : ∀ U, RealizesRootSet i f U.val (ξ U)
  radical : ∀ U, ∀ u ∈ (P U).points,
    u ∈ (Dynamic.unipotent (CommGroupScheme.groupHom (ξ U) ≫ i)).carrier (Over.mk (𝟙 _))
  wall : ∀ U V v, IsAdjacentAlong R a U.val V.val v → Nonempty (ChamberWall D i t f U V v (ξ U))

namespace ChamberGeometry

variable {D : ChamberFrame L R a} {i : S.toGrp ⟶ X.G} {t : S.toGrp ⟶ M.G}
  {f : B →ₗ[ℝ] V S} (C : ChamberGeometry D i t f) {K : Subgroup (rationalPoints X.G)}

/-- Test the middle factor against the opposite determinant and the wall height. -/
theorem positive (hK : SemistandardCompact i K)
    {U V : ↥(parabolics R a)} {v : a} (hv : IsAdjacentAlong R a U.val V.val v)
    (W : ChamberWall D i t f U V v (C.ξ U))
    (hH : SemistandardCompact W.s (K.comap (rationalPoints.map W.j)))
    (u : (C.P U).points) (m : rationalPoints M.G) (w : (C.P V).points)
    (hk : u.val * L.L.chart.i m * w.val ∈ K) : ∃ r : ℝ, 0 ≤ r ∧ D.height m = r • v := by
  have hr := ApartmentRootImage.signs X.D.reductive C.maximal D.roots U.property V.property
    (C.signs U) (C.signs V) W.signs
  have hm : L.L.chart.i m = rationalPoints.map (W.l ≫ W.j) m := by rw [W.inclusion, L.L.points]
  rw [hm] at hk
  obtain ⟨hz, χ, hχ, hle⟩ := hK.wall X.D.reductive C.maximal.isSplitSubtorus.1
    (C.ξ U) (C.ξ V) W.ζ W.wallLevi W.ambient hH W.chamberLevi t W.torus hr m u.val w.val
    (C.radical U u.val u.property) (C.radical V w.val w.property) hk
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (W.line m hz)
  have hfix := WallDeterminant.fixed M.D.reductive C.leviMaximal M.α W.n W.σ W.eH
    W.action W.correction W.fixed hχ
  let χ' : Weighted.FixedCharacter M.α := ⟨χ, hfix⟩
  have hneg : D.pair χ' v < 0 := by
    rw [C.pair, show χ'.val = χ from rfl, hχ]
    exact C.image.eval_neg X.D.reductive C.maximal D.roots U.property V.property hv
      (C.signs U) (C.signs V) W.signs W.wallLevi W.ambient
  have hpair : D.pair χ' (D.height m) ≤ 0 := by
    rw [ChamberFrame.height, D.evaluate]
    exact hle
  rw [← hc, map_smul, smul_eq_mul] at hpair
  refine ⟨c, ?_, hc.symm⟩
  exact le_of_not_gt fun h => hpair.not_gt (mul_pos_of_neg_of_neg h hneg)

/-- Use the same compact for all chamber charts. The only smaller groups
whose compact properties are used for positivity are the wall Levis. -/
def system (hK : SemistandardCompact i K)
    (hLevi : ∀ (ζ : cocharacterLattice S) {H : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffineHom H.X.hom] (j : H ⟶ X.G) (s : S.toGrp ⟶ H),
      (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy j →
      s ≫ j = i → SemistandardCompact s (K.comap (rationalPoints.map j))) : ChamberSystem D where
  base := C.base
  P := C.P
  baseRadical := C.baseRadical
  distinct := C.distinct
  covers := C.covers
  chambers := C.chambers
  contracts := C.contracts
  K := K
  compact := hK.maximal.1
  isOpen := hK.maximal.2.1
  maximal _ hH hle := hK.maximal.2.2.2 hH hle
  factor U g := by
    let A := (C.P U).toCoordinates K hK.maximal.1 hK.maximal.2.1
    have hi : A.chart.i = L.L.chart.i := by
      ext m
      rw [A.points, L.L.points, show A.levi ≫ A.incl = L.L.levi ≫ L.L.incl from (C.P U).inclusion]
    rw [← hi]
    exact hK.factor A g
  positive U V v hv := by
    obtain ⟨W⟩ := C.wall U V v hv
    exact C.positive hK hv W (hLevi W.ζ W.j W.s W.wallLevi W.ambient)

include C in
/-- The semistandard compact existence theorem supplies a chamber system. -/
theorem nonempty_system : Nonempty (ChamberSystem D) := by
  obtain ⟨K, hK, hLevi⟩ := semistandardCompact X.D.reductive i C.maximal
  exact ⟨C.system hK hLevi⟩

end ChamberGeometry
end Langlands.Stabilization.Local.WeightedPadic
