import Langlands.GroupScheme.Loop.PicardKernel
import Langlands.GroupScheme.Loop.IntegralityProof
import Langlands.GroupScheme.AffinePointFaithfullyFlatDescent

/-! # From a quotient of positive loops to the kernel on framed torsors -/

noncomputable section
set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

variable {K : Type u} [Field K]
  {G H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}

local notation "κ" => CommRingCat.of K

/-- A homomorphism on positive loops. Exactness may be checked after injective
extensions, and the covering condition only uses Noetherian tests. -/
structure PositiveQuotient (f : G ⟶ H) (Q : GroupScheme (Spec κ)) where
  q : positive (k := κ) H ⟶ Q.affinePointFunctor
  kill (A : CommAlgCat.{u} K) (x : (positive (k := κ) G).obj A) :
    q.app A (G.affinePointsTarget f ((disc κ).obj A) x) = 1
  lift (A : CommAlgCat.{u} K) (y : (positive (k := κ) H).obj A) :
    q.app A y = 1 → ∃ (B : CommAlgCat.{u} K) (i : A ⟶ B), Function.Injective i.hom ∧
      ∃ x : (positive (k := κ) G).obj B,
        G.affinePointsTarget f ((disc κ).obj B) x = (positive (k := κ) H).map i y
  cover (A : CommAlgCat.{u} K) [IsNoetherianRing A] (z : Q.affinePointFunctor.obj A) :
    ∃ (B : CommAlgCat.{u} K) (_ : IsNoetherianRing B) (i : A ⟶ B), i.hom.toRingHom.FaithfullyFlat ∧
      ∃ y : (positive (k := κ) H).obj B, q.app B y = Q.affinePointFunctor.map i z

/-- Triviality of a positive loop on the truncated disc. -/
def DiscCongruent (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    (n : ℕ) (A : CommAlgCat.{u} K) (x : (positive (k := κ) G).obj A) : Prop :=
  Lie.affineMap G (Ideal.Quotient.mkₐ (PowerSeries K)
    (Ideal.span {(PowerSeries.X : PowerSeries A) ^ n})) x = 1

/-- Uniform lifting with bounded loss of congruence depth. -/
def DeepLifting (f : G ⟶ H) : Prop :=
  ∃ d : ℕ, ∀ (n : ℕ) (A : CommAlgCat.{u} K) (y : (positive (k := κ) H).obj A),
    DiscCongruent H (n + d) A y → ∃ x : (positive (k := κ) G).obj A,
      G.affinePointsTarget f ((disc κ).obj A) x = y ∧ DiscCongruent G n A x

namespace PositiveQuotient

variable {f : G ⟶ H}
  (hf : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f))
  {A B : CommAlgCat.{u} K}

/-- The unique Laurent lift of a positive loop in the target. -/
def back (f : G ⟶ H)
    (hf : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f))
    (A : CommAlgCat.{u} K) : (positive (k := κ) H).obj A →* (loop (k := κ) G).obj A :=
  (MulEquiv.ofBijective (G.affinePointsTarget f ((punctured κ).obj A))
    (bijective_loops f hf A)).symm.toMonoidHom.comp ((inclusion (k := κ) H).app A).hom

@[simp] theorem back_spec (y : (positive (k := κ) H).obj A) :
    G.affinePointsTarget f ((punctured κ).obj A) (back f hf A y) = (inclusion (k := κ) H).app A y :=
  (MulEquiv.ofBijective (G.affinePointsTarget f ((punctured κ).obj A))
    (bijective_loops f hf A)).apply_symm_apply _

theorem back_map (i : A ⟶ B) (y : (positive (k := κ) H).obj A) :
    (loop (k := κ) G).map i (back f hf A y) =
      back f hf B ((positive (k := κ) H).map i y) := by
  apply (show Function.Injective (G.affinePointsTarget f ((punctured κ).obj B)) from
    (bijective_loops f hf B).injective)
  rw [back_spec]
  refine (DFunLike.congr_fun (G.affinePointsTarget_naturality f ((punctured κ).map i))
    (back f hf A y)).symm.trans ?_
  change (loop (k := κ) H).map i (G.affinePointsTarget f ((punctured κ).obj A) (back f hf A y)) = _
  rw [back_spec]
  exact (ConcreteCategory.congr_hom ((inclusion (k := κ) H).naturality i) y).symm

theorem back_image (x : (positive (k := κ) G).obj A) :
    back f hf A (G.affinePointsTarget f ((disc κ).obj A) x) = (inclusion (k := κ) G).app A x := by
  apply (show Function.Injective (G.affinePointsTarget f ((punctured κ).obj A)) from
    (bijective_loops f hf A).injective)
  refine (back_spec hf _).trans ?_
  exact DFunLike.congr_fun (G.affinePointsTarget_naturality f ((restrict κ).app A)) x

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

theorem ker_iff {Q : GroupScheme (Spec (CommRingCat.of K))} (P : PositiveQuotient f Q)
    (hf : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f))
    (A : CommAlgCat.{u} K) (y : (positive (k := κ) H).obj A) :
    P.q.app A y = 1 ↔ ∃ x : (positive (k := κ) G).obj A, x ≫ f.hom.hom = y := by
  constructor
  · intro hy
    obtain ⟨B, i, hi, x, hx⟩ := P.lift A y hy
    have h : back f hf A y ∈ integral (k := κ) G A := by
      apply (((integrality (k := κ) G A).2 i hi).1 _).mp
      rw [back_map, ← hx, back_image]
      exact ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := h
    refine ⟨z, (integrality (k := κ) H A).1 ?_⟩
    change (inclusion (k := κ) H).app A (G.affinePointsTarget f ((disc κ).obj A) z) = _
    refine (DFunLike.congr_fun (G.affinePointsTarget_naturality f ((restrict κ).app A)) z).trans ?_
    exact (congrArg (G.affinePointsTarget f ((punctured κ).obj A)) hz).trans (back_spec hf y)
  · rintro ⟨x, rfl⟩
    exact P.kill A x

end PositiveQuotient

end Langlands.GroupScheme.Loop
