import Langlands.Endoscopy.Classification.AubertBaseField
import Langlands.Endoscopy.Classification.LocalPrincipalGeometricInductionProof

/-! # Class coverage on a single incident chamber -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open SimultaneousTransfer TraceFormula HarmonicAnalysis
open scoped Classical
universe u g r b d

variable {G : LocalGroup.{g}} {H : LocalGroup.{r}} {M : LocalGroup.{b}} {N : LocalGroup.{d}}
  {θ : MulAut G.X} {τ : MulAut M.X}
  {P : Descent G θ M τ} {Q : Descent H 1 N 1}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem common_conjugate {A : Type*} [Group A] {σ : MulAut A} {p q m : A}
    (hp : (TwistedSpace.ofAut σ).IsConjugate ⊤ p m)
    (hq : (TwistedSpace.ofAut σ).IsConjugate ⊤ q m) :
    (TwistedSpace.ofAut σ).IsConjugate ⊤ p q := by
  obtain ⟨x, _, hx⟩ := hp
  obtain ⟨y, _, hy⟩ := hq
  refine ⟨x * y⁻¹, trivial, ?_⟩
  rw [TwistedSpace.conj_mul, hx, ← hy, ← TwistedSpace.conj_mul, mul_inv_cancel]
  change (1 : A)⁻¹ * q * σ 1 = q
  simp

namespace Descent

/-- The two representatives become an extension pair after moving the
ambient point and shifting the Levi point into the chamber. -/
def InChamber {G : LocalGroup.{g}} {M : LocalGroup.{b}} {θ : MulAut G.X} {τ : MulAut M.X}
    (P : Descent G θ M τ) (C : Set M.X) (z : Subgroup.center M.X)
    (x : Orbit G θ) (y : Orbit M τ) : Prop :=
  ∃ x' y', x.Corresponds (θ := θ) (τ := θ) (ContinuousMulEquiv.refl G.X) (fun _ => rfl) x' ∧
    Orbit.Shift z y y' ∧ P.Extends y' x' ∧ y'.point ∈ C

variable {K : OpenSubgroup G.X} {φ : SchwartzBruhat M.X} {z : Subgroup.center M.X}
    {C : Set M.X} {I T : Type*} {x : I → Orbit G θ} {y : T → Orbit M τ}
    {rel : I → T → Prop}

theorem OnRay.cover_empty (hr : P.OnRay K φ z.val C)
    (hs : ∀ i j t, twistedConj θ.toMonoidHom t (x i).point = (x j).point → i = j)
    (hmiss : ∀ i, ¬ (x i).Intersects (P.chart.i '' C)) (he : T → False)
    (h : M.X) (hh : φ h ≠ 0) : P.ClassCover K z.val h x y rel := by
  obtain ⟨hK, hc⟩ := hr.2 h hh
  refine ⟨hK, ?_, fun i => (he i).elim, fun j => (he j).elim, ?_⟩
  · rintro i j _ ⟨t, _, ht⟩
    exact hs i j t ht
  · rintro i m hm ⟨t, _, ht⟩
    exact (hmiss i ⟨t, z.val * m, (hc m hm).1, ht.symm⟩).elim

theorem OnRay.cover (hc : ChamberStatement.{g,b}) (hr : P.OnRay K φ z.val C)
    (hs : ∀ i j t, twistedConj θ.toMonoidHom t (x i).point = (x j).point → i = j)
    (e : T ≃ I) (he : ∀ j, rel (e j) j)
    (hp : ∀ j, P.InChamber C z (x (e j)) (y j))
    (h : M.X) (hh : φ h ≠ 0) : P.ClassCover K z.val h x y rel := by
  obtain ⟨hK, hC⟩ := hr.2 h hh
  let S := {m : M.X | m * h⁻¹ ∈ P.level K}
  have pair (j : T) :
      (∀ m ∈ S, (TwistedSpace.ofAut θ).IsConjugate ⊤ (x (e j)).point
        (P.chart.i (z.val * m)) ↔ (TwistedSpace.ofAut τ).IsConjugate ⊤ (y j).point m) ∧
      ((y j).Intersects S → P.Corresponds z.val h (x (e j)) (y j)) := by
    obtain ⟨x', y', h₁, h₂, h₃, h₄⟩ := hp j
    exact (hc P).2 C (P.level K) z h _ x' _ y' hr.1 hC h₁ h₂ h₃ h₄
  refine ⟨hK, ?_, ?_, fun j hj => ⟨e j, he j, (pair j).2 hj⟩, ?_⟩
  · rintro i j _ ⟨t, _, ht⟩
    exact hs i j t ht
  · rintro i j ⟨t, ht⟩ hij
    have hi : (TwistedSpace.ofAut τ).IsConjugate ⊤ (y i).point
        ((TwistedSpace.ofAut τ).conj t (y i).point) := ⟨t, trivial, rfl⟩
    obtain ⟨v, _, hv⟩ := hij
    have hj' : (TwistedSpace.ofAut τ).IsConjugate ⊤ (y j).point
        ((TwistedSpace.ofAut τ).conj t (y i).point) := by
      refine ⟨v⁻¹ * t, trivial, ?_⟩
      rw [← hv, ← TwistedSpace.conj_mul, mul_inv_cancel_left]
    obtain ⟨w, _, hw⟩ := common_conjugate (((pair i).1 _ ht).mpr hi)
      (((pair j).1 _ ht).mpr hj')
    exact e.injective (hs _ _ w hw)
  · intro i m hm hconj
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨j, ((pair j).1 m hm).mp hconj⟩

end Descent

private theorem point_mem {C : Set M.X} {x : Orbit G θ} {y : Orbit M τ}
    (hp : P.Extends y x) (hx : x.point ∈ P.chart.i '' C) : y.point ∈ C := by
  obtain ⟨m, hm, he⟩ := hx
  rw [hp.1, P.inclusion] at he
  exact P.chart.inj he ▸ hm

set_option maxHeartbeats 900000 in
theorem Deforms.row [SecondCountableTopology M.X] [SecondCountableTopology N.X]
    [M.haar.IsMulRightInvariant] [N.haar.IsMulRightInvariant]
    {rows : Set (Row G H θ)} {R : Row G H θ} {C : Set M.X} {D : Set N.X}
    {z : Subgroup.center M.X} {w : Subgroup.center N.X} {c : ℂˣ}
    (hd : Deforms F P Q rows C D z w c) (hb : Bifactor.LeviBifactorStatement.{u,b,g})
    (hf : CentralFamilyStatement.{u,g,r,b,d}) (hp : Replete rows) (hr : R ∈ rows)
    (hs : ∀ x ∈ R.source, x.Intersects (P.chart.i '' C))
    (ht : ∀ y ∈ R.target, y.Intersects (Q.chart.i '' D)) :
    ∃ (V : ↥(Row.enlarge {V | ∃ S ∈ rows, Row.Restricts F P Q V S}))
      (e : V.val.source ≃ R.source) (e' : V.val.target ≃ R.target),
      (∀ x, R.factor (e x).val = c * V.val.factor x.val) ∧
      (∀ x, P.InChamber C z (e x).val x.val) ∧
      (∀ y, Q.InChamber D w (e' y).val y.val) := by
  choose g hg using fun x : R.source => hs x.val x.property
  choose h hh using fun y : R.target => ht y.val y.property
  obtain ⟨S, hS, ρ, hρ, hρ'⟩ := (hp R hr).2 g h
  have hs' (x : Orbit G θ) (hx : x ∈ S.source) : x.point ∈ P.chart.i '' C := by
    obtain ⟨i, hi⟩ := ρ.src.surjective ⟨x, hx⟩
    change (⟨x,hx⟩ : S.source).val.point ∈ _
    rw [← hi, hρ]
    exact hg i
  have ht' (y : Orbit H 1) (hy : y ∈ S.target) : y.point ∈ Q.chart.i '' D := by
    obtain ⟨i, hi⟩ := ρ.tgt.surjective ⟨y, hy⟩
    change (⟨y,hy⟩ : S.target).val.point ∈ _
    rw [← hi, hρ']
    exact hh i
  obtain ⟨a, b, χ, t, rfl, rfl, rfl, hfamily⟩ := hd S hS hs' ht'
  obtain ⟨V, hV, U, ⟨e, e', hx, hy, he⟩, f, f', hfx, hfy⟩ := hf P Q rows a b χ t S hfamily
  refine ⟨⟨V, hV⟩, f.trans (e.trans ρ.src.symm), f'.trans (e'.trans ρ.tgt.symm), ?_, ?_, ?_⟩
  · intro x
    simp only [Equiv.trans_apply]
    rw [ρ.factor, Equiv.apply_symm_apply, ← he.eq hb, (hfx x).2]
  · intro x
    have hc := ρ.twisted (ρ.src.symm (e (f x)))
    rw [Equiv.apply_symm_apply] at hc
    exact ⟨_, _, hc, (hfx x).1, hx (f x), point_mem (hx (f x)) (hs' _ (e (f x)).property)⟩
  · intro y
    have hc := ρ.stable (ρ.tgt.symm (e' (f' y)))
    rw [Equiv.apply_symm_apply] at hc
    exact ⟨_, _, hc, hfy y, hy (f' y), point_mem (hy (f' y)) (ht' _ (e' (f' y)).property)⟩

end Langlands.Endoscopy.Classification.PrincipalCuts
