import Langlands.Endoscopy.Rigid.Global.CanonicalClass

/-! # Changing the tower in the adelic condition

The inverse limit complex of Kaletha, *Global rigid inner forms*, §3.5,
can be computed on any exhaustive tower for fixed lifts. We transport
both two-cocycles and the degree-one cochains comparing them.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois Resolution

universe u

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {S : Tower F} (R : Tower F)

namespace AdelicComplex

local notation "Ā" => GeometricAdeles F

private def atT (x : ∀ n, AdelicT ι (S.stage n)) (i : Index F) : AdelicT ι i :=
  downT ι Ā (S.covers i).choose_spec (x (S.covers i).choose)

private def atU (x : ∀ n, AdelicU ι (S.stage n)) (i : Index F) : AdelicU ι i :=
  downU ι Ā (S.covers i).choose_spec (x (S.covers i).choose)

private theorem atT_eq (x : ∀ n, AdelicT ι (S.stage n))
    (hx : ∀ m n (h : m ≤ n), downT ι Ā (S.mono h) (x n) = x m)
    {i : Index F} {n : ℕ} (h : i ≤ S.stage n) : atT x i = downT ι Ā h (x n) := by
  unfold atT
  rcases le_total (S.covers i).choose n with e | e
  · rw [← hx _ _ e, downT_trans _ _ _ _ h]
  · rw [← hx _ _ e, downT_trans _ _ _ _ (S.covers i).choose_spec]

private theorem atU_eq (x : ∀ n, AdelicU ι (S.stage n))
    (hx : ∀ m n (h : m ≤ n), downU ι Ā (S.mono h) (x n) = x m)
    {i : Index F} {n : ℕ} (h : i ≤ S.stage n) : atU x i = downU ι Ā h (x n) := by
  unfold atU
  rcases le_total (S.covers i).choose n with e | e
  · rw [← hx _ _ e, downU_trans _ _ _ _ h]
  · rw [← hx _ _ e, downU_trans _ _ _ _ (S.covers i).choose_spec]

private theorem down_atT (x : ∀ n, AdelicT ι (S.stage n))
    (hx : ∀ m n (h : m ≤ n), downT ι Ā (S.mono h) (x n) = x m)
    {i j : Index F} (h : i ≤ j) : downT ι Ā h (atT x j) = atT x i := by
  rw [atT_eq x hx (Index.trans h (S.covers j).choose_spec)]
  exact downT_trans _ _ _ _ _ _

private theorem down_atU (x : ∀ n, AdelicU ι (S.stage n))
    (hx : ∀ m n (h : m ≤ n), downU ι Ā (S.mono h) (x n) = x m)
    {i j : Index F} (h : i ≤ j) : downU ι Ā h (atU x j) = atU x i := by
  rw [atU_eq x hx (Index.trans h (S.covers j).choose_spec)]
  exact downU_trans _ _ _ _ _ _

/-- Project both coordinates of a cocycle to the stages of another tower. -/
def Cocycle.reindex (c : Cocycle ι S) : Cocycle ι R where
  a n g := atT (fun k => c.a k g) (R.stage n)
  b n σ := atU (fun k => c.b k σ) (R.stage n)
  continuous_a n := (continuous_of_discreteTopology
    (f := downT ι Ā (S.covers (R.stage n)).choose_spec)).comp (c.continuous_a _)
  continuous_b n := (continuous_of_discreteTopology
    (f := downU ι Ā (S.covers (R.stage n)).choose_spec)).comp (c.continuous_b _)
  down_a _ _ h g := down_atT (fun k => c.a k g) (fun m n e => c.down_a m n e g) (R.mono h)
  down_b _ _ h σ := down_atU (fun k => c.b k σ) (fun m n e => c.down_b m n e σ) (R.mono h)
  closed n σ τ υ := by
    have e := congrArg (downT ι Ā (S.covers (R.stage n)).choose_spec)
      (c.closed _ σ τ υ)
    simp only [map_mul, downT_smul] at e
    exact e
  compatible n σ τ := by
    have e := congrArg (downU ι Ā (S.covers (R.stage n)).choose_spec)
      (c.compatible _ σ τ)
    simp only [map_mul, downU_smul, downU_isogeny] at e
    exact e

/-- Transport a witness of equality without making new coboundary choices. -/
def Change.reindex {c d : Cocycle ι S} (w : Change c d) :
    Change (c.reindex R) (d.reindex R) where
  t n σ := atT (fun k => w.t k σ) (R.stage n)
  u n := atU w.u (R.stage n)
  continuous_t n := (continuous_of_discreteTopology
    (f := downT ι Ā (S.covers (R.stage n)).choose_spec)).comp (w.continuous_t _)
  down_t _ _ h σ := down_atT (fun k => w.t k σ) (fun m n e => w.down_t m n e σ) (R.mono h)
  down_u _ _ h := down_atU w.u w.down_u (R.mono h)
  first n σ τ := by
    have e := congrArg (downT ι Ā (S.covers (R.stage n)).choose_spec) (w.first _ σ τ)
    simp only [map_mul, downT_smul] at e
    exact e
  second n σ := by
    have e := congrArg (downU ι Ā (S.covers (R.stage n)).choose_spec) (w.second _ σ)
    simp only [map_mul, downU_smul, downU_isogeny] at e
    exact e

theorem Cocycle.ext {c d : Cocycle ι S} (ha : ∀ n g, c.a n g = d.a n g)
    (hb : ∀ n σ, c.b n σ = d.b n σ) : c = d := by
  have ea : c.a = d.a := funext fun n => funext (ha n)
  have eb : c.b = d.b := funext fun n => funext (hb n)
  cases c
  cases d
  cases ea
  cases eb
  rfl

theorem Cocycle.reindex_self (c : Cocycle ι S) : c.reindex S = c := by
  apply Cocycle.ext
  · intro n g
    exact (atT_eq (fun k => c.a k g) (fun m l h => c.down_a m l h g)
      (S.mono (le_refl n))).trans (downT_self _ _ _ _)
  · intro n σ
    exact (atU_eq (fun k => c.b k σ) (fun m l h => c.down_b m l h σ)
      (S.mono (le_refl n))).trans (downU_self _ _ _ _)

theorem Cocycle.reindex_reindex (T : Tower F) (c : Cocycle ι S) :
    (c.reindex R).reindex T = c.reindex T := by
  apply Cocycle.ext
  · intro n g
    exact down_atT (fun k => c.a k g) (fun m l h => c.down_a m l h g)
      (R.covers (T.stage n)).choose_spec
  · intro n σ
    exact down_atU (fun k => c.b k σ) (fun m l h => c.down_b m l h σ)
      (R.covers (T.stage n)).choose_spec

/-- Change the tower on degree-two classes of the inverse limit complex. -/
def reindex : H2 ι S → H2 ι R :=
  Quotient.map (Cocycle.reindex R) (by
    rintro c d ⟨w⟩
    exact ⟨w.reindex R⟩)

theorem reindex_toClass (c : Cocycle ι S) : reindex R c.toClass = (c.reindex R).toClass := rfl

theorem reindex_self (x : H2 ι S) : reindex S x = x := by
  induction x using Quotient.inductionOn with
  | _ c => exact congrArg Cocycle.toClass c.reindex_self

theorem reindex_reindex (T : Tower F) (x : H2 ι S) :
    reindex T (reindex R x) = reindex T x := by
  induction x using Quotient.inductionOn with
  | _ c => exact congrArg Cocycle.toClass (c.reindex_reindex R T)

/-- Canonical identification of the two degree-two quotients. -/
def towerEquiv (S : Tower F) (ι : PlaceEmbeddings F (AlgebraicClosure F)) :
    H2 ι S ≃ H2 ι R where
  toFun := reindex R
  invFun := reindex S
  left_inv x := (reindex_reindex R S x).trans (reindex_self x)
  right_inv x := (reindex_reindex S R x).trans (reindex_self x)

theorem reindex_ofBand (S : Tower F) (c : AdelicBandCocycle ι) :
    reindex R (ofBand S c).toClass = (ofBand R c).toClass := by
  rw [reindex_toClass]
  apply congrArg Cocycle.toClass
  apply Cocycle.ext
  · intro n g
    change downT ι Ā (S.covers (R.stage n)).choose_spec
      (embed _ _ _ (proj _ _ _ (c.val g))) = embed _ _ _ (proj _ _ _ (c.val g))
    rw [downT_embed, proj_transition]
  · intro n _
    exact map_one (downU ι Ā (S.covers (R.stage n)).choose_spec)

end AdelicComplex

open AdelicComplex

theorem BandH2.reindex_adelicImage (S : Tower F) (ξ : BandH2 ι) :
    reindex R (ξ.adelicImage S) = ξ.adelicImage R := by
  induction ξ using Quotient.inductionOn with
  | _ c => exact reindex_ofBand R S c.adelize

theorem LocalExtensions.reindex_adelic (S : Tower F) (W : LocalExtensions F)
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) :
    reindex R (W.adelic ι S) = W.adelic ι R :=
  reindex_ofBand R S (AdelicShapiro.cocycle (decompositionSection ι) (representatives W))

variable {ξ : BandH2 ι}

theorem BandH2.AdelicCondition.changeTower (h : ξ.AdelicCondition S) : ξ.AdelicCondition R := by
  obtain ⟨W, hW, e⟩ := h
  refine ⟨W, hW, ?_⟩
  rw [← ξ.reindex_adelicImage R S, ← W.reindex_adelic R S, e]

theorem BandH2.IsCanonical.changeTower (h : ξ.IsCanonical S) : ξ.IsCanonical R :=
  ⟨h.finite, h.adelic.changeTower R⟩

theorem BandH2.isCanonical_iff (S : Tower F) : ξ.IsCanonical S ↔ ξ.IsCanonical R :=
  ⟨fun h => h.changeTower R, fun h => h.changeTower S⟩

end Langlands.Endoscopy.Rigid.Global
