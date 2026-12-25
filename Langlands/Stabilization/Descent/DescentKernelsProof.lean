import Langlands.Stabilization.Descent.DescentKernels

/-! # Kernel comparison through the two paths of the centre diagram -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.Data Endoscopy.Parameter

namespace CentreDiagram

section
variable {P Q S : Type*} [Group P] [Group Q] [Group S]

private theorem compositeIndex (f : P →* Q) (g : Q →* S) (hf : Function.Surjective f) :
    f.ker.relIndex (g.comp f).ker = Nat.card g.ker := by
  have e : (g.comp f).ker.map f = g.ker := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨x, hy, rfl⟩
  rw [Subgroup.relIndex_ker, e]

private theorem compositeCard (f : P →* Q) (g : Q →* S) (hf : Function.Surjective f) :
    Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card g.ker := by
  have h : f.ker ≤ (g.comp f).ker := by
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
  rw [← compositeIndex f g hf, mul_comm]
  simpa only [inf_of_le_left h] using (Subgroup.relIndex_mul_card f.ker (g.comp f).ker).symm

private theorem quotientCard (N : Subgroup P) [N.Normal] (g : P ⧸ N →* S)
    (K : Subgroup P) (h : ∀ x : P, g (QuotientGroup.mk x) = 1 ↔ x ∈ K) :
    Nat.card g.ker = N.relIndex K := by
  have e : (g.comp (QuotientGroup.mk' N)).ker = K := Subgroup.ext h
  rw [← compositeIndex (QuotientGroup.mk' N) g (QuotientGroup.mk'_surjective N),
    e, QuotientGroup.ker_mk']

private theorem piCard {V : Type*} [Fintype V] {X Y : V → Type*}
    [∀ v, Group (X v)] [∀ v, Group (Y v)] (f : ∀ v, X v →* Y v) :
    Nat.card (MonoidHom.piMap f).ker = ∏ v, Nat.card (f v).ker := by
  let e : (MonoidHom.piMap f).ker ≃ (∀ v, (f v).ker) :=
    { toFun := fun x v => ⟨x.val v, congrFun (MonoidHom.mem_ker.mp x.property) v⟩
      invFun := fun y => ⟨fun v => (y v).val, funext fun v => (y v).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans Nat.card_pi

end

private theorem localCard (c : LocalCentreDiagram) :
    Nat.card c.branch.ker = c.Z.relIndex (c.R ⊓ c.L) := by
  rw [← Subgroup.relIndex_subgroupOf (H := c.Z) (K := c.R ⊓ c.L)
    (L := c.M) (inf_le_left.trans c.r_le)]
  apply quotientCard
  intro x
  change ((QuotientGroup.mk x : c.M ⧸ c.R.subgroupOf c.M),
    (QuotientGroup.mk x.val : c.H ⧸ c.L)) = (1, 1) ↔ _
  rw [Prod.mk.injEq, QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff]
  rfl

private theorem rightCard (c : LocalCentreDiagram) :
    Nat.card (c.first.prodMap c.second).ker = Nat.card c.first.ker * Nat.card c.second.ker := by
  rw [MonoidHom.ker_prodMap, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod]

variable {W : Type*} [Group W] [TopologicalSpace W] {A B : TwistedMatrixLGroup W}
  {a : W → ComplexGL A.n} {b : W → ComplexGL B.n}
  {D : EndoscopicDatum A a} {E : EndoscopicDatum B b} {V : Type*} (c : CentreDiagram D E V)

private theorem diagonalCard : Nat.card c.diagonal.ker = c.G'.relIndex c.common := by
  apply quotientCard
  intro x
  rw [common, Subgroup.mem_iInf, funext_iff]
  exact forall_congr' fun v => QuotientGroup.eq_one_iff (c.loc v x)

private theorem verticalCard : Nat.card c.vertical.ker = c.G.relIndex (c.G' ⊓ c.M) := by
  rw [← Subgroup.relIndex_subgroupOf (H := c.G) (K := c.G' ⊓ c.M)
    (L := c.M) inf_le_right]
  apply quotientCard
  intro x
  change (QuotientGroup.mk x.val : c.H ⧸ c.G') = 1 ↔ x.val ∈ c.G' ∧ x.val ∈ c.M
  rw [QuotientGroup.eq_one_iff, and_iff_left x.property]

private theorem ambientIndex : c.G.relIndex c.G' = barredCentreOrder D := by
  unfold G G'
  rw [← Subgroup.map_top, Subgroup.relIndex_map_map_of_injective _ _ c.inj,
    Subgroup.relIndex_top_right]
  rfl

private theorem leviIndex : c.M.index = barredCentreOrder E := by
  have h : (⊤ : Subgroup (fixedH E)).map c.levi.toMonoidHom = ⊤ := by
    rw [Subgroup.map_top, MonoidHom.range_eq_top]
    exact c.levi.surjective
  unfold M
  rw [← Subgroup.relIndex_top_right, ← h,
    Subgroup.relIndex_map_map_of_injective _ _ c.levi.injective, Subgroup.relIndex_top_right]
  rfl

private theorem verticalFactor (hell : D.IsElliptic) (hf : barredCentreOrder E ≠ 0)
    (hs : Function.Surjective c.vertical) : (Nat.card c.vertical.ker : ℚ)⁻¹ = iLevi D E := by
  have hj : c.M ⊔ c.G' = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y, hy⟩ := hs (QuotientGroup.mk x)
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (c.G.subgroupOf c.M) y
    exact Subgroup.mem_sup.mpr ⟨m.val, m.property, m.val⁻¹ * x, QuotientGroup.eq.mp hy,
      mul_inv_cancel_left _ _⟩
  have hrel : c.M.relIndex c.G' = barredCentreOrder E := by
    rw [← Subgroup.relIndex_sup_left, hj, Subgroup.relIndex_top_right, c.leviIndex]
  have hi : Nat.card c.vertical.ker * barredCentreOrder E = barredCentreOrder D := by
    rw [c.verticalCard, ← hrel, ← Subgroup.inf_relIndex_right (H := c.M) (K := c.G'),
      inf_comm c.M, Subgroup.relIndex_mul_relIndex c.G (c.G' ⊓ c.M) c.G'
        (le_inf (Subgroup.map_le_range _ _) c.compatible) inf_le_left, c.ambientIndex]
  have hf' : (barredCentreOrder E : ℚ) ≠ 0 := by exact_mod_cast hf
  rw [iLevi, ite_eq_left hell, ← hi, Nat.cast_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hf', mul_one]

end CentreDiagram

open CentreDiagram

/-- Compare inverse orders of the kernels of the two paths in VI.6.10 (12). -/
theorem descentKernels : DescentKernelsStatement := by
  intro W _ _ A B a b D E V _ c d hell hf hs hdiag hd hcomm
  have hleft := c.verticalFactor hell hf hs
  refine ⟨fun v => localCard (c.place v), hleft, c.diagonalCard, ?_⟩
  let p := fun v => (c.place v).first.prodMap (c.place v).second
  let q := fun v => (c.place v).branch
  have hpaths : (MonoidHom.piMap p).comp d =
      (MonoidHom.piMap q).comp (c.diagonal.comp c.vertical) := by
    exact MonoidHom.ext fun x => funext (hcomm x)
  have h := congrArg (fun f => Nat.card (MonoidHom.ker f)) hpaths
  have hcomp : Function.Surjective (c.diagonal.comp c.vertical) := hdiag.comp hs
  rw [compositeCard d _ hd, compositeCard _ _ hcomp,
    compositeCard c.vertical c.diagonal hs, piCard, piCard] at h
  have hq := congrArg (fun z : ℕ => (z : ℚ)⁻¹) h
  simp only [p, q, rightCard, localCard, Nat.cast_mul, Nat.cast_prod, mul_inv,
    ← Finset.prod_inv_distrib, hleft, c.diagonalCard] at hq
  exact hq

end Langlands.Stabilization.Descent
