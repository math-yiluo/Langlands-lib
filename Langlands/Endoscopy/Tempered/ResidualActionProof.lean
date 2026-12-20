import Langlands.Endoscopy.Tempered.ResidualActionStatement
import Langlands.Endoscopy.Tempered.ResidualSpectrumProof

/-! # The determinant permutation on residual packet occurrences

The full-spectrum facts of `ResidualSpectrumStatement` supply independence, the component
splitting of tests and a determinant twist on all admissible irreducible classes. The
permutation of occurrences pulls back multiplication by the character `(-1)^det` of the full
component quotient along the bijective pairing. It preserves connected labels, and the fiber
hypothesis then identifies the image of each occurrence with its determinant twist. -/

noncomputable section
open scoped Classical

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet

universe u v w i g r o j b

/-- Two admissible irreducible classes whose chosen models are equivalent coincide. -/
private theorem irr_eq_of_equiv {G : LocalGroup.{g}} {c c' : LocalGroup.Irr.{g,r} G}
    (h : Nonempty ((G.model c).representation.Equiv (G.model c').representation)) :
    c = c' := by
  obtain ⟨hc, ec⟩ := c.val.exists_eq.choose_spec
  obtain ⟨hc', ec'⟩ := c'.val.exists_eq.choose_spec
  exact Subtype.ext (ec.symm.trans
    (((SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv hc hc').mpr h).trans ec'))

/-- `ResidualActionStatement` follows from `ResidualSpectrumStatement` at the same key. -/
theorem residualAction_of_spectrum (hspec : ResidualSpectrumStatement.{u,v,w,i,g,r,o}) :
    ResidualActionStatement.{u,v,w,i,g,r,o,j,b} := by
  intro W _ _ K B x hkind hz hreg hmf hbij J _ L χ hη hχ hstab hfiber
  obtain ⟨hind, htests, hdet⟩ := hspec B x hreg
  obtain ⟨d, hd⟩ := hdet χ hχ
  have hbij' : Function.Bijective (B.packet x).pairing := hbij
  have hmf' : Function.Injective (B.packet x).label := hmf
  -- The character `(-1)^det` of the full component quotient.
  let ε : AddChar (B.P x).family.Full ℂ :=
    parityCharacter.compAddMonoidHom ((B.P x).family.evenDet hz).toAddMonoidHom
  have hε (s : A (B.P x).I) : ε ((B.P x).family.centralRelations.mkQ s) =
      parityCharacter ((B.P x).family.det s) := rfl
  have hεε : ε * ε = 1 := by
    ext y
    show parityCharacter _ * parityCharacter _ = 1
    rw [← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]
  -- Multiplication by `ε`, pulled back along the bijective pairing.
  let e := Equiv.ofBijective _ hbij'
  let σ : (B.packet x).Occ → (B.packet x).Occ := fun a => e.symm (ε * (B.packet x).pairing a)
  have hσ (a : (B.packet x).Occ) : (B.packet x).pairing (σ a) = ε * (B.packet x).pairing a :=
    e.apply_symm_apply _
  have hinv : Function.Involutive σ := fun a =>
    hbij'.1 (by rw [hσ, hσ, ← mul_assoc, hεε, one_mul])
  -- `ε` is trivial on the image of the connected component group.
  have hεq (y : L.B) : ε (L.q y) = 1 := by
    obtain ⟨s, hs, hsy⟩ := (L.presents.2 (L.q y)).mp ⟨y, rfl⟩
    rw [← hsy, hε, LinearMap.mem_ker.mp (hs (Or.inr hkind)), AddChar.map_zero_eq_one]
  -- Hence `σ` preserves connected labels.
  have hρ (a : (B.packet x).Occ) : L.ρ (σ a) = L.ρ a := hη (by
    ext y
    rw [← L.pairing, ← L.pairing, hσ, AddChar.mul_apply, hεq, one_mul])
  -- An occurrence equivalent to the twist of `a` carries the twisted label.
  have htw {a c : (B.packet x).Occ}
      (h : Nonempty ((packetRep B x c).Equiv (twist χ (packetRep B x a)))) :
      (B.packet x).label c = d.twist ((B.packet x).label a) := by
    obtain ⟨f⟩ := h
    obtain ⟨f'⟩ := hd ((B.packet x).label a)
    exact irr_eq_of_equiv (G := B.group x) ⟨f.trans f'.symm⟩
  have hweight (a : (B.packet x).Occ) (s : A (B.P x).I) :
      (B.packet x).pairing (σ a) ((B.P x).family.centralRelations.mkQ s) =
        parityCharacter ((B.P x).family.det s) *
          (B.packet x).pairing a ((B.P x).family.centralRelations.mkQ s) := by
    rw [hσ, AddChar.mul_apply, hε]
  by_cases hall : ∀ s, s ∈ (B.P x).family.plus
  · -- Trivial determinant: `q` is onto, so connected labels separate occurrences.
    have hq : Function.Surjective L.q := by
      intro y
      obtain ⟨s, rfl⟩ := (B.P x).family.centralRelations.mkQ_surjective y
      exact (L.presents.2 _).mpr ⟨s, fun _ => hall s, rfl⟩
    have hρinj : Function.Injective L.ρ := by
      intro a c h
      apply hbij'.1
      ext y
      obtain ⟨y, rfl⟩ := hq y
      rw [L.pairing, L.pairing, h]
    have hself (a : (B.packet x).Occ) :
        Nonempty ((packetRep B x a).Equiv (twist χ (packetRep B x a))) := by
      obtain ⟨c, hc⟩ := hstab a
      have hca : c = a := hρinj ((hfiber a c).mpr (Or.inr hc))
      subst hca
      exact hc
    have hε1 : ε = 1 := by
      ext y
      obtain ⟨s, rfl⟩ := (B.P x).family.centralRelations.mkQ_surjective y
      rw [hε, LinearMap.mem_ker.mp (hall s), AddChar.map_zero_eq_one, AddChar.one_apply]
    have hσid (a : (B.packet x).Occ) : σ a = a := hbij'.1 (by rw [hσ, hε1, one_mul])
    have hσlab (a : (B.packet x).Occ) :
        (B.packet x).label (σ a) = d.twist ((B.packet x).label a) := by
      rw [hσid]
      exact htw (hself a)
    exact ⟨hind, htests, ⟨d, ⟨{ perm := hinv.toPerm σ, label := hσlab, weight := hweight }⟩⟩,
      fun a => ⟨fun _ => hall, fun _ => hself a⟩⟩
  · -- Nontrivial determinant: `σ` has no fixed point, so `σ a` is the other member.
    obtain ⟨s₀, hs₀⟩ := not_forall.mp hall
    have hne (a : (B.packet x).Occ) : σ a ≠ a := by
      intro h
      have h1 : ε = 1 := mul_eq_right.mp ((hσ a).symm.trans (congrArg _ h))
      have h2 := hε s₀
      rw [h1, AddChar.one_apply] at h2
      have h3 : parityCharacter ((B.P x).family.det s₀) = -1 :=
        ite_eq_right fun h0 => hs₀ (LinearMap.mem_ker.mpr h0)
      rw [h3] at h2
      norm_num at h2
    have hσlab (a : (B.packet x).Occ) :
        (B.packet x).label (σ a) = d.twist ((B.packet x).label a) :=
      htw (((hfiber a (σ a)).mp (hρ a)).resolve_left (hne a))
    exact ⟨hind, htests, ⟨d, ⟨{ perm := hinv.toPerm σ, label := hσlab, weight := hweight }⟩⟩,
      fun a => ⟨fun h => (hne a (hmf' ((hσlab a).trans (htw h).symm))).elim,
        fun h => (hs₀ (h s₀)).elim⟩⟩

/-- The determinant permutation of residual packet occurrences, with its signs and the
self-twist criterion, for every residual packet. -/
theorem residualAction : ResidualActionStatement.{u,v,w,i,g,r,o,j,b} :=
  residualAction_of_spectrum residualSpectrum

end Langlands.Endoscopy.Tempered
