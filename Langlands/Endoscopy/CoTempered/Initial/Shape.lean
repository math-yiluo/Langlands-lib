import Langlands.Endoscopy.CoTempered.InitialRatio
import Langlands.Endoscopy.CoTempered.InitialRecoveryProof

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure
open scoped Classical

universe u w
variable {W : Type w} {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

private def onlyIndex (Y : Type*) : (Σ _ : Fin 1, Y) ≃ Y where
  toFun z := z.2
  invFun y := ⟨0, y⟩
  left_inv := by rintro ⟨i,x⟩; rw [Subsingleton.elim i 0]
  right_inv _ := rfl

private theorem oneGL (hA : ArthurBlocksStatement.{u}) {h a b : ℕ+}
    (ψ : ARep nonarchimedean (weilSubgroup F E) (h.val * a.val * b.val))
    (τ : LRep nonarchimedean (weilSubgroup F E) h.val)
    (hg : ∀ t i j l m r s, (ψ.val t).val
      (finProdFinEquiv (finProdFinEquiv (i,l),r)) (finProdFinEquiv (finProdFinEquiv (j,m),s)) =
      arthurBlock τ a b t ((i,l),r) ((j,m),s))
    (ha : a = 1) : InitialGLShape F E (associatedArtinRep ψ) τ b := by
  subst a
  let e : (Σ _ : Fin 1, (Fin h × Fin ((1 : ℕ+) : ℕ)) × Fin b) ≃
      Fin (h.val * (1 : ℕ+).val * b.val) :=
    (onlyIndex _).trans ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)
  obtain ⟨e',he'⟩ := hA F E ψ (fun _ : Fin 1 => τ) (fun _ => 1) (fun _ => b) e 1
    (by
      intro t
      simp only [Units.val_one, Matrix.one_mul, Matrix.mul_one]
      ext x y
      obtain ⟨⟨z,⟨⟨i,l⟩,r⟩⟩,rfl⟩ := e.surjective x
      obtain ⟨⟨z',⟨⟨j,m⟩,s⟩⟩,rfl⟩ := e.surjective y
      rw [Subsingleton.elim z' z]
      simp only [Matrix.reindex_apply,Matrix.submatrix_apply,e.symm_apply_apply]
      refine (hg t i j l m r s).trans ?_
      symm
      apply Matrix.blockDiagonal'_apply_eq) (onlyIndex (Fin b)).symm
  exact ⟨e',1,he'⟩

theorem shapeGL_of_factors (hA : ArthurBlocksStatement.{u}) (X : StarFactors.{u})
    (ha : X.a.val = 1) (σ : LRep nonarchimedean (weilSubgroup X.F X.E) X.h)
    (hr : ∀ w, σ.val (w,1) = X.ρ w) :
    InitialGLShape X.F X.E (associatedArtinRep X.conjugateGL)
      (match X.lift with | none => σ | some s => s.conjugateL σ) X.b := by
  refine oneGL (h := X.h) (a := X.a) (b := X.b) hA X.conjugateGL _ ?_ (Subtype.ext ha)
  rintro ⟨⟨w,d⟩,u⟩ i j l m r s
  have entry (t : weilSubgroup X.F X.E) :
      (X.δ.val (t,d)).val (finProdFinEquiv (i,l)) (finProdFinEquiv (j,m)) =
        (σ.val (t,1)).val i j * GlobalGL.arthurEntry X.a d l m := by
    rw [hr]
    exact X.deligne t d i j l m
  unfold StarFactors.conjugateGL
  cases X.lift with
  | none =>
    refine (X.arthur (w,d) u (finProdFinEquiv (i,l)) (finProdFinEquiv (j,m)) r s).trans ?_
    exact congrArg (· * GlobalGL.arthurEntry X.b u r s) (entry w)
  | some v =>
    refine (X.arthur (v.action w,d) u (finProdFinEquiv (i,l)) (finProdFinEquiv (j,m)) r s).trans ?_
    exact congrArg (· * GlobalGL.arthurEntry X.b u r s) (entry (v.action w))

private theorem enumStrings {r : ℕ} (b : Fin r → W) (d : Fin r → ℕ+) {R : ℕ}
    (σ : Fin R ≃ Σ i, Fin (d i)) :
    initialStrings (Finset.univ.val.map fun i => (b i,(d i : ℕ))) =
      Finset.univ.val.map fun k : Fin R =>
        (b (σ k).1, ((d (σ k).1 : ℕ) : ℤ) - 1 - 2 * ((σ k).2 : ℕ), (1 : ℕ)) := by
  let f (k : Σ i, Fin (d i)) := (b k.1, ((d k.1 : ℕ) : ℤ) - 1 - 2 * (k.2 : ℕ), (1 : ℕ))
  change _ = Finset.univ.val.map (f ∘ σ)
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv,initialStrings,Multiset.bind_map]
  change _ = Multiset.map _ (Finset.univ.val.bind (fun i : Fin r =>
    (Finset.univ : Finset (Fin (d i))).val.map (Sigma.mk i)))
  rw [Multiset.map_bind]
  apply Multiset.bind_congr
  intro i _
  rw [Multiset.map_map]
  rfl

theorem shapeArthur_of_blocks (hA : ArthurBlocksStatement.{u}) {N r : ℕ} {m : W → ℕ}
    (ψ : ARep nonarchimedean (weilSubgroup F E) N)
    (ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b))
    (b : Fin r → W) (d : Fin r → ℕ+)
    (e : (Σ i, (Fin (m (b i)) × Fin ((1 : ℕ+) : ℕ)) × Fin (d i)) ≃ Fin N) (g : ComplexGL N)
    (hg : ∀ t : ASource nonarchimedean (weilSubgroup F E),
      g.val * (ψ.val t).val =
        Matrix.reindex e e (Matrix.blockDiagonal' fun i => arthurBlock (ρ (b i)) 1 (d i) t) * g.val) :
    InitialFamilyShape F E (associatedArtinRep ψ) ρ
      (initialStrings (Finset.univ.val.map fun i => (b i,(d i : ℕ)))) := by
  let σ := (Fintype.equivFin (Σ i, Fin (d i))).symm
  obtain ⟨e',he'⟩ := hA F E ψ (fun i => ρ (b i)) (fun _ => 1) d e g hg σ
  exact ⟨_,fun k => b (σ k).1,_,_,e',g,enumStrings b d σ,he'⟩

/-- Twists in a standard parameter. The Weil classes are conjugate
self-dual, so reflection only reverses the doubled exponent. -/
def standardTwists (φ₀ : Multiset (W × ℕ)) (s : Multiset (W × ℤ × ℕ)) :=
  φ₀.map zeroTwist + (s + s.map fun t => (t.1,-t.2.1,t.2.2))

theorem standardTwists_initial (φ : Multiset (W × ℕ)) :
    standardTwists (initialRest φ (initialPositive φ)) (initialStandard φ) =
      initialTwists φ (initialPositive φ) := by
  unfold standardTwists initialStandard initialTwists
  congr 1
  rw [← Multiset.coe_mapAddMonoidHom, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [Multiset.coe_mapAddMonoidHom,Multiset.map_singleton]
  rfl

theorem standardTwists_recovery {U : Type*} {S : DerivativeSystem W} {j : S.Rep ↪ U}
    {a : Equiv.Perm U} {D D' : W → ℕ → Module.End ℕ (U →₀ ℕ)}
    {I : W → Module.End ℕ (U →₀ ℕ)} {res : U → S.Rep} {seg : U → Multiset (W × ℤ × ℕ)}
    (K : InitialStandardStep S j a D' I res seg)
    (σ : S.Rep) (R : InitialRecoveryRules S j a D D' I (S.param σ)) (hr : InitialReduced S σ)
    (ho : ∀ b d, (b,1) ∈ S.param σ → (b,d) ∈ S.param σ → Odd d) :
    standardTwists (S.param (res (a (j σ)))) (seg (a (j σ))) =
      initialTwists (S.param σ) (initialPositive (S.param σ)) := by
  obtain ⟨hs,hp,_⟩ := initialRecovery _ _ _ _ _ _ _ _ K σ R hr ho
  rw [hs,hp,standardTwists_initial]

end Langlands.Endoscopy.CoTempered
