import Langlands.BaseChange.Unitary.SimilitudeNormDeformation

/-! # The centralizer isomorphism of an ordered norm pair -/

noncomputable section

set_option autoImplicit false

open Langlands.TraceFormula Topology

namespace Langlands.BaseChange.Unitary

variable {X Y : Type} [Group X] [Group Y]

private theorem mem_ordinaryCentralizer_iff {a g : X} :
    a ∈ twistedCentralizer (MonoidHom.id X) g ↔ Commute a g := by
  rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
  rfl

/-- Comparisons through an ordinary conjugator coincide on the centralizer
when the centralizer of the source is commutative. -/
theorem conj_eq_on_commutativeCentralizer {c d g u a : Y}
    (hc : c⁻¹ * g * c = u) (hd : d⁻¹ * g * d = u) (ha : Commute a g)
    (hcomm : ∀ x y, Commute x g → Commute y g → Commute x y) :
    c⁻¹ * a * c = d⁻¹ * a * d := by
  have hdc : Commute (d * c⁻¹) g := by
    calc
      d * c⁻¹ * g = d * (c⁻¹ * g * c) * c⁻¹ := by group
      _ = g * (d * c⁻¹) := by rw [hc, ← hd]; group
  have hda := hcomm (d * c⁻¹) a hdc ha
  calc
    c⁻¹ * a * c = d⁻¹ * ((d * c⁻¹) * a) * c := by group
    _ = d⁻¹ * (a * (d * c⁻¹)) * c := by rw [hda.eq]
    _ = d⁻¹ * a * d := by group

variable [TopologicalSpace X] [TopologicalSpace Y] [IsTopologicalGroup Y]

/-- Conjugation of the fixed-point embedding identifies the ordinary centralizer
with the twisted centralizer of an element whose ordered norm it meets. -/
theorem exists_centralizerEquiv_of_orderedNorm (j : X →* Y) (hj : IsEmbedding j)
    (θ : Y →* Y) (d : ℕ) (hθ : ∀ z : Y, (θ^[d]) z = z)
    (hfix : ∀ z : Y, z ∈ Set.range j ↔ θ z = z)
    {g : X} {u c : Y} (hc : c⁻¹ * j g * c = similitudeOrderedNorm θ d u)
    (hcomm : ∀ a b, Commute a (j g) → Commute b (j g) → Commute a b) :
    ∃ e : twistedCentralizer (MonoidHom.id X) g ≃ₜ* twistedCentralizer θ u,
      ∀ a, (e a).val = c⁻¹ * j a.val * c := by
  let C := twistedCentralizer (MonoidHom.id X) g
  let T := twistedCentralizer θ u
  let p := c * u * (θ c)⁻¹
  have hfixed (a : X) : θ (j a) = j a := (hfix (j a)).1 ⟨a, rfl⟩
  have hn : (θ c)⁻¹ * j g * θ c = u⁻¹ * (c⁻¹ * j g * c) * u := by
    have h := congrArg θ hc
    rw [map_mul, map_mul, map_inv, hfixed, similitudeOrderedNorm_shift θ d hθ, ← hc] at h
    exact h
  have hp : Commute p (j g) := by
    calc
      p * j g = c * u * ((θ c)⁻¹ * j g * θ c) * (θ c)⁻¹ := by dsimp [p]; group
      _ = j g * p := by rw [hn]; dsimp [p]; group
  let f : C →* T :=
    { toFun := fun a => ⟨c⁻¹ * j a.val * c, by
        have ha := ((mem_ordinaryCentralizer_iff).1 a.property).map j
        have hab := (hcomm p (j a.val) hp ha).eq
        have ht : (c⁻¹ * j a.val * c) * u = u * θ (c⁻¹ * j a.val * c) := by
          rw [map_mul, map_mul, map_inv, hfixed]
          calc
            _ = c⁻¹ * (j a.val * p) * θ c := by dsimp [p]; group
            _ = c⁻¹ * (p * j a.val) * θ c := by rw [hab]
            _ = _ := by dsimp [p]; group
        rw [mem_twistedCentralizer, mul_assoc, ← ht, ← mul_assoc, inv_mul_cancel, one_mul]⟩
      map_one' := Subtype.ext (by
        change c⁻¹ * j (1 : X) * c = 1
        rw [map_one, mul_one, inv_mul_cancel])
      map_mul' a b := Subtype.ext (by
        change c⁻¹ * j (a.val * b.val) * c = (c⁻¹ * j a.val * c) * (c⁻¹ * j b.val * c)
        rw [map_mul]
        group) }
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply hj.injective
    have hab' : c⁻¹ * j a.val * c = c⁻¹ * j b.val * c :=
      congrArg (fun z : T => z.val) hab
    exact (MulAut.conj c⁻¹).injective (by
      simpa only [MulAut.conj_apply, inv_inv] using hab')
  have hfsurj : Function.Surjective f := by
    intro b
    let z := c * b.val * c⁻¹
    have hbn := commute_orderedNorm_of_mem_twistedCentralizer θ d hθ b.property
    have hz : Commute z (j g) := by
      calc
        z * j g = c * (b.val * (c⁻¹ * j g * c)) * c⁻¹ := by dsimp [z]; group
        _ = c * ((c⁻¹ * j g * c) * b.val) * c⁻¹ := by rw [hc, hbn.eq]
        _ = j g * z := by dsimp [z]; group
    have hb' : θ b.val = u⁻¹ * b.val * u := by
      calc
        θ b.val = u⁻¹ * (b.val * (b.val⁻¹ * u * θ b.val)) := by group
        _ = u⁻¹ * b.val * u := by
          rw [(mem_twistedCentralizer θ u b.val).1 b.property, mul_assoc]
    have hzf : θ z = z := by
      calc
        θ z = p⁻¹ * z * p := by
          dsimp [p, z]
          rw [map_mul, map_mul, map_inv, hb']
          group
        _ = z := by rw [mul_assoc, ← (hcomm p z hp hz).eq, ← mul_assoc, inv_mul_cancel, one_mul]
    obtain ⟨a, ha⟩ := (hfix z).2 hzf
    have hag : Commute a g := Commute.of_map hj.injective (ha.symm ▸ hz)
    refine ⟨⟨a, mem_ordinaryCentralizer_iff.2 hag⟩, Subtype.ext ?_⟩
    change c⁻¹ * j a * c = b.val
    rw [ha]
    dsimp [z]
    group
  let e := MulEquiv.ofBijective f ⟨hfinj, hfsurj⟩
  refine ⟨{ toMulEquiv := e
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun _ => rfl⟩
  · exact ((continuous_const.mul (hj.continuous.comp continuous_subtype_val)).mul
      continuous_const).subtype_mk _
  · have he (b : T) : j (e.symm b).val = c * b.val * c⁻¹ := by
      have hb := congrArg (fun z : T => z.val) (e.apply_symm_apply b)
      change c⁻¹ * j (e.symm b).val * c = b.val at hb
      rw [← hb]
      group
    refine (hj.continuous_iff.2 ?_).subtype_mk _
    change Continuous (fun b : T => j (e.symm b).val)
    simp_rw [he]
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const

end Langlands.BaseChange.Unitary
