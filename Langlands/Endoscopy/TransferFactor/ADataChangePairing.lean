import Langlands.Endoscopy.TransferFactor.ADataChangeEvaluation
import Langlands.Endoscopy.LocalDuality.TorusDualityProof
import Mathlib.SetTheory.Cardinal.Order

/-! # Local duality for the change cocycle on one orbit -/

noncomputable section

open Classical CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.ADataChange.Family

open LocalDuality Rigid

universe u

variable {F K X : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup X]
  {ρ : Representation ℤ (K ≃ₐ[F] K) X} {R : Finset X}
  {T S : CommGroupScheme (Spec (CommRingCat.of F))}
  (D : Family ρ R T) (g : Gauge ρ R)
  (ho : IsOpen (ρ.asGroupHom.ker : Set (K ≃ₐ[F] K)))

/-- A scalar fixed by the stabilizer of a root has a well-defined
translate at every member of its orbit. -/
private theorem translate {a : X} {u : Kˣ} (hu : u ∈ rootFieldUnits ρ a)
    {σ τ : K ≃ₐ[F] K} (h : ρ σ a = ρ τ a) :
    Units.map (σ : K →* K) u = Units.map (τ : K →* K) u := by
  apply Units.ext
  have he := hu (τ⁻¹ * σ) (by
    rw [map_mul, Module.End.mul_apply, h, Representation.inv_self_apply])
  exact (AlgEquiv.apply_symm_apply τ (σ (u : K))).symm.trans (congrArg τ he)

theorem class_eq_one_of_norm {a : X} (ha : a ∈ R)
    (htrans : ∀ x ∈ R, ∃ σ, ρ σ a = x) (hn : IsRootNorm ρ a (D.b a)) :
    D.changeClass g ho = 1 := by
  obtain ⟨u, hu, τ, hτ, he⟩ := hn
  let d (x : X) := if hx : x ∈ R then
    Units.map ((htrans x hx).choose : K →* K) u else 1
  have hd (σ : K ≃ₐ[F] K) : d (ρ σ a) = Units.map (σ : K →* K) u := by
    unfold d
    rw [dite_eq_left (g.roots.galois_mem σ a ha)]
    exact translate hu (htrans _ (g.roots.galois_mem σ a ha)).choose_spec
  apply D.class_eq_one_of_factor g ho (d := d)
  · intro σ x hx
    obtain ⟨s, rfl⟩ := htrans x hx
    rw [hd, ← Module.End.mul_apply, ← map_mul, hd]
    rfl
  · intro x hx
    obtain ⟨s, rfl⟩ := htrans x hx
    have hb : D.b a = u * Units.map (τ : K →* K) u := Units.ext he
    rw [D.equiv s a ha, hb, map_mul, hd, ← map_neg, ← hτ,
      ← Module.End.mul_apply, ← map_mul ρ, hd]
    rfl

theorem class_eq_one_asymmetric (hasym : ∀ x ∈ R, ¬ IsSymmetric ρ x) :
    D.changeClass g ho = 1 := by
  let _ : LinearOrder (Quotient (orbitSetoid ρ)) := linearOrderOfSTO WellOrderingRel
  let q := Quotient.mk (orbitSetoid ρ)
  let d (x : X) := if q x < q (-x) then D.b x else 1
  have eq (σ : K ≃ₐ[F] K) (x : X) : q (ρ σ x) = q x := Quotient.sound ⟨σ, rfl⟩
  apply D.class_eq_one_of_factor g ho (d := d)
  · intro σ x hx
    unfold d
    rw [← map_neg, eq, eq, D.equiv σ x hx]
    split <;> simp
  · intro x hx
    have hn : q (-x) ≠ q x := fun he => hasym x hx (Quotient.exact he)
    unfold d
    rw [neg_neg, D.even x hx]
    rcases lt_or_gt_of_ne hn with h | h <;> simp [h, not_lt_of_ge h.le]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsSepClosure F K]

/-- The class of the signed cocycle for a non-norm pairs by evaluation at
any one signed basis vector. -/
private theorem value_signed (hT : IsTorus T.toGrp)
    (e : Gauge.signed R ≃+ Ylat F K T)
    (he : ∀ σ m, e (g.action σ m) = torusAction F K T σ (e m))
    (hy : ∀ x ∈ R, D.y x = e (g.vec x)) {a : X} (ha : a ∈ R)
    (htrans : ∀ x ∈ R, ∃ σ, ρ σ a = x) (hs : IsSymmetric ρ a)
    (hn : ¬ IsRootNorm ρ a (D.b a)) (κ : fixedDual (torusAction F K T)) :
    HasTorusValue F K T κ (D.changeClass g ho) (κ.val (ofAdd (e (g.vec a)))) := by
  have hsplit := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (E := K) T hT
  have hc : D.changeClass g ho ≠ 1 :=
    fun h => hn (g.norm_of_trivial hsplit e D hy he ho h ha hs)
  obtain ⟨d, hd, _⟩ := (torusDuality F K T hT).1.2.2.1
  have hne : (d (D.changeClass g ho)).toAdd.val ≠ 0 := by
    intro h
    apply hc
    apply d.injective
    rw [map_one]
    exact congrArg ofAdd (Subtype.ext h)
  apply (hd κ _ _).mp
  change onCoinvariants (torusAction F K T) κ
    (ofAdd (d (D.changeClass g ho)).toAdd.val) = _
  rw [g.coinvariant e he ha htrans _ hne]
  rfl

/-- Push the signed cocycle forward along the map induced by the
cocharacters in the given family. -/
theorem value_nonnorm (hr : TorusGaloisCocharacterRealizationStatement.{u})
    (hT : IsTorus T.toGrp) {a : X} (ha : a ∈ R)
    (htrans : ∀ x ∈ R, ∃ σ, ρ σ a = x) (hs : IsSymmetric ρ a)
    (hn : ¬ IsRootNorm ρ a (D.b a)) (κ : fixedDual (torusAction F K T)) :
    HasTorusValue F K T κ (D.changeClass g ho) (κ.val (ofAdd (D.y a))) := by
  obtain ⟨S, f, e, hS, he, hf⟩ := g.realize hr ho hT D.neg D.galois
  let E : Family ρ R S :=
    { y := fun x => e (g.vec x)
      b := D.b
      neg := fun x hx => by rw [g.vec_neg hx, map_neg]
      even := D.even
      galois := fun σ x hx => by rw [← g.action_vec σ hx, he]
      equiv := D.equiv }
  obtain ⟨p, ⟨hp, _⟩, _⟩ := (torusDuality F K S hS).2 T hT f
  obtain ⟨ξ, hη, _⟩ := hp κ
  have hval := E.value_signed g ho hS e he (fun _ _ => rfl) ha htrans hs hn ξ
  rw [hη, hf a ha] at hval
  obtain ⟨d, hd, _⟩ := (torusDuality F K T hT).1.2.2.1
  apply (hd κ _ _).mp
  rw [← D.map_changeClass g ho E f hf rfl]
  exact (torusCupDescent F K S T hS hT f ξ κ hη _ _ _ hval ((hd κ _ _).mp rfl)).symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K] in
theorem kappa_eq_neg_one {a : X} (ha : a ∈ R) (hs : IsSymmetric ρ a)
    (κ : fixedDual (torusAction F K T)) (hn : κ.val (ofAdd (D.y a)) ≠ 1) :
    κ.val (ofAdd (D.y a)) = -1 := by
  obtain ⟨σ, hσ⟩ := hs
  have he := κ.property σ (D.y a)
  rw [← D.galois σ a ha, hσ, D.neg a ha, ofAdd_neg, map_inv] at he
  have hsq : ((κ.val (ofAdd (D.y a)) : ℂˣ) : ℂ) ^ 2 = 1 := by
    rw [pow_two, ← Units.val_mul, inv_eq_iff_mul_eq_one.mp he, Units.val_one]
  apply Units.ext
  exact (sq_eq_one_iff.mp hsq).resolve_left (fun h => hn (Units.ext h))

end Langlands.Endoscopy.TransferFactor.ADataChange.Family
