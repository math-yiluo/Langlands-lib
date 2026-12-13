import Langlands.GroupScheme.Absolute.StronglyRegularTorusPointProof
import Langlands.GroupScheme.GeneralLinearPointTopology
import Langlands.GroupScheme.FlagCoreTorus

/-! # Separation of torus points by a faithful diagonal representation -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 3000

open AlgebraicGeometry CategoryTheory Topology Filter Matrix
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

variable {E : Type} [Field E] {n : Type} [Fintype n] [DecidableEq n]

private theorem diagonal_rigidity {A : Type} [CommRing A] (r : E →+* A)
    (g x y : n → E) (h : ∀ i j, g i ≠ g j → x i ≠ y j) (c : Matrix n n A)
    (hc : diagonal (r ∘ x) * c = c * diagonal (r ∘ y)) :
    diagonal (r ∘ g) * c = c * diagonal (r ∘ g) := by
  ext i j
  simp only [diagonal_mul, mul_diagonal, Function.comp_apply]
  by_cases hij : g i = g j
  · rw [hij, mul_comm]
  have he := congrFun (congrFun hc i) j
  simp only [diagonal_mul, mul_diagonal, Function.comp_apply] at he
  have hz : r (x i - y j) * c i j = 0 := by
    rw [map_sub, sub_mul, he, mul_comm, sub_self]
  have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h i j hij))).map r
  have hcij : c i j = 0 := hu.mul_right_inj.mp (hz.trans (mul_zero _).symm)
  rw [hcij, mul_zero, zero_mul]

variable {G : GroupScheme (Spec (CommRingCat.of E))}
  {T : CommGroupScheme (Spec (CommRingCat.of E))}
local notation "P" => CommAlgCat.of E E

theorem matrix_on_test (ρ : MatrixRepresentation G n) (x : G.affinePoints P)
    (d : n → E) (hd : (ρ.affineMatrix P x : Matrix n n E) = diagonal d)
    (A : CommAlgCat (CommRingCat.of E)) :
    (ρ.affineMatrix A (G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId E A)) x) : Matrix n n A) =
      diagonal (algebraMap E A ∘ d) := by
  rw [show G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId E A)) x =
    (algSpec (CommRingCat.of E)).map (CommAlgCat.ofHom (Algebra.ofId E A)).op ≫ x from rfl,
    ρ.affineMatrix_naturality]
  change (ρ.affineMatrix P x : Matrix n n E).map (algebraMap E A) = _
  rw [hd]
  ext i j
  by_cases hij : i = j
  · subst j; simp
  · simp [diagonal_apply_ne _ hij]

variable [TopologicalSpace E] [T2Space E]

omit [Field E] [DecidableEq n] in
private theorem diagonal_separation {X : Type} [TopologicalSpace X] (g : X)
    (d : X → n → E) (hd : ∀ i, Continuous fun x => d x i) :
    ∃ U ∈ 𝓝 g, ∀ x ∈ U, ∀ y ∈ U, ∀ i j, d g i ≠ d g j → d x i ≠ d y j := by
  have he : ∀ᶠ p : X × X in 𝓝 (g, g), ∀ i j, d g i ≠ d g j → d p.1 i ≠ d p.2 j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : d g i = d g j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    exact ((((hd i).comp continuous_fst).continuousAt (x := (g, g))).ne_iff_eventually_ne
      ((hd j).comp continuous_snd).continuousAt |>.mp hij).mono (fun _ h _ => h)
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.mp he
  exact ⟨U ∩ V, inter_mem hU hV, fun x hx y hy => h (a := (x, y)) ⟨hx.1, hy.2⟩⟩

private local instance : TopologicalSpace (G.affinePoints P) := G.affinePointsTopologicalSpace P

/-- In a small patch of a split torus, even a transporter over an arbitrary
coefficient algebra must centralize the original point. -/
theorem exists_splitTransporterNeighborhood [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (t : T.toGrp ⟶ G) (ht : IsSplitTorus T.toGrp) (g : G.affinePoints P)
    (hg : g ∈ (GroupScheme.affinePointsTarget T.toGrp t P).range) :
    ∃ U ∈ 𝓝 g, ∀ x ∈ U, x ∈ (GroupScheme.affinePointsTarget T.toGrp t P).range →
      ∀ y ∈ U, y ∈ (GroupScheme.affinePointsTarget T.toGrp t P).range →
      ∀ (A : CommAlgCat (CommRingCat.of E)) (c : G.affinePoints A),
        let f := G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId E A))
        f x * c = c * f y → f g * c = c * f g := by
  obtain ⟨N, ρ, hρ⟩ := affineLinearEmbeddingStatement E G inferInstance inferInstance
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  have : Mono ρ.hom.hom := Over.mono_of_mono_left _
  obtain ⟨σ, hσ, hdiag⟩ := StronglyRegularTorusPoint.exists_rationalDiagonal ρ t ht
  let d (x : G.affinePoints P) (i : Fin N) : E := σ.affineMatrix P x i i
  have hd (i : Fin N) : Continuous fun x => d x i := by
    have hcont := (GeneralLinear.continuous_affinePointsEquiv (Fin N) (CommRingCat.of E) P).comp
      (G.continuous_affinePointsTarget P σ)
    exact (continuous_apply i).comp (Matrix.GeneralLinearGroup.continuous_apply _ hcont i)
  have hD (x : G.affinePoints P) (hx : x ∈ (GroupScheme.affinePointsTarget T.toGrp t P).range) :
      (σ.affineMatrix P x : Matrix (Fin N) (Fin N) E) = diagonal (d x) := by
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨u, hu⟩ := hdiag (FlagCore.baseAffineTestIso.hom ≫ a)
    rw [FlagCore.rationalMatrix_baseAffineTestIso, MatrixRepresentation.affineMatrix_restrict] at hu
    change (σ.affineMatrix P (a ≫ t.hom.hom) : Matrix (Fin N) (Fin N) E) =
      diagonal fun i => σ.affineMatrix P (a ≫ t.hom.hom) i i
    rw [hu]
    simp
  obtain ⟨U, hU, hs⟩ := diagonal_separation g d hd
  refine ⟨U, hU, ?_⟩
  intro x hx hx' y hy hy' A c f hc
  have he := congrArg (fun z => (σ.affineMatrix A z : Matrix (Fin N) (Fin N) A)) hc
  dsimp only [f] at he ⊢
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, matrix_on_test σ x _ (hD x hx'),
    matrix_on_test σ y _ (hD y hy')] at he
  apply (cancel_mono σ.hom.hom).mp
  apply (GeneralLinear.affinePointsEquiv (Fin N) (CommRingCat.of E) A).injective
  change σ.affineMatrix A (_ * c) = σ.affineMatrix A (c * _)
  apply Units.ext
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, matrix_on_test σ g _ (hD g hg)]
  exact diagonal_rigidity (algebraMap E A) _ _ _ (hs x hx y hy) _ he

end Langlands.BaseChange.Unitary
