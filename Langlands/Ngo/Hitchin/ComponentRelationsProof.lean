import Langlands.Ngo.Hitchin.ComponentRelations
import Langlands.Ngo.Local.ImageDualProof
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Separation by characters and variation of cocharacter relations -/

open Representation Multiplicative

universe u v w z

namespace Langlands.Ngo.Hitchin

variable {M : Type v} [AddCommGroup M] {K : Type w} [Field K]

/-- A character detecting a nonzero element, including one of infinite order. -/
private theorem exists_detecting_character (K : Type w) [Field K] [IsAlgClosed K] [CharZero K]
    {C : Type z} [AddCommGroup C] {c : C} (hc : c ≠ 0) :
    ∃ χ : Multiplicative C →* Kˣ, χ (ofAdd c) ≠ 1 := by
  let H := AddSubgroup.zmultiples c
  let g : Multiplicative H := ofAdd ⟨c, AddSubgroup.mem_zmultiples c⟩
  have hg : g ≠ 1 := fun h => hc (congrArg (fun y : Multiplicative H => y.toAdd.val) h)
  have hgen (x : Multiplicative H) : x ∈ Subgroup.zpowers g := by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp x.toAdd.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, congrArg ofAdd (Subtype.ext hn)⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hg)
  have : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K p
  have hu := hζ.isUnit_unit hp.ne_zero
  have hdiv := hu.eq_orderOf.symm.dvd.trans hd
  let κ := monoidHomOfForallMemZpowers hgen hdiv
  obtain ⟨χ, hχ⟩ := ((Local.imageDual H.subtype).2.2 K κ).mp (by
    intro x hx
    rw [show x = 0 from Subtype.ext hx, ofAdd_zero, map_one])
  refine ⟨χ, ?_⟩
  change (χ.comp H.subtype.toMultiplicative) g ≠ 1
  rw [hχ]
  simpa only [κ, monoidHomOfForallMemZpowers_apply_gen] using hu.ne_one hp.one_lt

private theorem mem_annihilator {S : Set (Multiplicative M →* Kˣ)} {m : M} :
    m ∈ cocharacterAnnihilator S ↔ ∀ κ ∈ S, κ (ofAdd m) = 1 := by
  simp only [cocharacterAnnihilator, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
  rfl

private theorem antitone_annihilator :
    Antitone (cocharacterAnnihilator (M := M) (K := K)) := by
  intro S T hST m hm
  exact mem_annihilator.mpr fun κ hκ => mem_annihilator.mp hm κ (hST hκ)

private theorem annihilator_of_pullback (K : Type w) [Field K] [IsAlgClosed K] [CharZero K]
    {C : Type z} [AddCommGroup C] (q : M →+ C) :
    cocharacterAnnihilator {κ : Multiplicative M →* Kˣ |
      ∃ χ : Multiplicative C →* Kˣ, χ.comp q.toMultiplicative = κ} = q.ker := by
  ext m
  rw [mem_annihilator, AddMonoidHom.mem_ker]
  constructor
  · intro h
    by_contra hm
    obtain ⟨χ, hχ⟩ := exists_detecting_character K hm
    exact hχ (h _ ⟨χ, rfl⟩)
  · rintro hm _ ⟨χ, rfl⟩
    change χ (ofAdd (q m)) = 1
    rw [hm, ofAdd_zero, map_one]

private theorem neutral_eq_annihilator (K : Type w) [Field K] [IsAlgClosed K] [CharZero K]
    {G : Type u} [Group G] (ρ : Representation ℤ G M) (P : Subgroup G × Subgroup G) :
    neutralRelations ρ P = cocharacterAnnihilator
      (Local.fixedDualPoints (ρ.comp P.2.subtype) K : Set (Multiplicative M →* Kˣ)) := by
  let τ := ρ.comp P.2.subtype
  let e := Local.coinvariantDualEquiv τ K
  rw [neutralRelations, ← annihilator_of_pullback K]
  apply congrArg cocharacterAnnihilator
  ext κ
  constructor
  · rintro ⟨χ, rfl⟩
    exact (e χ).property
  · intro hκ
    exact ⟨e.symm ⟨κ, hκ⟩, congrArg Subtype.val (e.apply_symm_apply ⟨κ, hκ⟩)⟩

/-- Recover cocharacter kernels from dual images and compare both kinds of
relations as the inertia and monodromy subgroups increase. -/
theorem cocharacterRelations : ComponentRelationsStatement.{u,v,w,z} := by
  intro M _ K _ _ _
  refine ⟨fun _ _ q => annihilator_of_pullback K q, ?_⟩
  intro G _ ρ W₀
  have hfixed : Antitone (fun P : Subgroup G × Subgroup G =>
      (Local.fixedDualPoints (ρ.comp P.2.subtype) K : Set (Multiplicative M →* Kˣ))) := by
    intro P Q hPQ κ hκ σ m
    exact hκ ⟨σ.val, hPQ.2 σ.property⟩ m
  have hcomp : Antitone (componentDualPoints ρ W₀) := by
    intro P Q hPQ κ hκ
    exact ⟨hfixed hPQ hκ.1, hPQ.1.trans hκ.2⟩
  refine ⟨hfixed, hcomp, ?_, antitone_annihilator.comp hcomp, ?_⟩
  · intro P Q hPQ
    rw [neutral_eq_annihilator K ρ P, neutral_eq_annihilator K ρ Q]
    exact antitone_annihilator (hfixed hPQ)
  · intro P
    refine ⟨neutral_eq_annihilator K ρ P, ?_⟩
    rw [neutral_eq_annihilator K ρ P]
    exact antitone_annihilator (fun _ hκ => hκ.1)

end Langlands.Ngo.Hitchin
