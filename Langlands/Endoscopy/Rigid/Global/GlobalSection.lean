import Langlands.Endoscopy.Rigid.Global.GerbeComparison
import Langlands.Cohomology.Profinite.Coinduced.Quotient

/-! # The class of an arbitrary profinite global extension

Section coordinates for the extension in §3.6 of Kaletha, *Global rigid
inner forms*. In particular the extension need not have been constructed
from a cocycle in order to have a continuous cohomology class.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois ProfiniteCohomology

universe u

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} (E : PExtension ι)

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "A" => P ι (AlgebraicClosure F)

/-- A continuous normalized section of the global extension. -/
structure GlobalSection where
  s : Γ → E.carrier
  continuous : Continuous s
  proj : ∀ σ, E.proj (s σ) = σ
  one : s 1 = 1

namespace GlobalSection

theorem nonempty : Nonempty (GlobalSection E) := by
  let q := E.proj.toMonoidHom
  have hclosed : IsClosed (q.ker : Set E.carrier) :=
    isClosed_eq E.proj.continuous continuous_const
  obtain ⟨s, hs, hps, hs1⟩ := exists_continuous_section q.ker hclosed
  let e := QuotientGroup.quotientKerEquivOfSurjective q E.surjective_proj
  have he : Continuous e := (QuotientGroup.isQuotientMap_mk q.ker).continuous_iff.mpr
    E.proj.continuous
  have hi : Continuous e.symm := (he.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous
  refine ⟨⟨s ∘ e.symm, hs.comp hi, fun σ => ?_, ?_⟩⟩
  · change e (s (e.symm σ) : E.carrier ⧸ q.ker) = σ
    rw [hps, e.apply_symm_apply]
  · rw [Function.comp_apply, map_one, hs1]

/-- One choice of section for each extension. -/
def ofExtension : GlobalSection E := (nonempty E).some

variable {E} (a : GlobalSection E)

private theorem exists_coord : ∃ p : E.carrier → A, Continuous p ∧
    ∀ x, x = E.incl (p x) * a.s (E.proj x) :=
  E.liftDifference continuous_id (a.continuous.comp E.proj.continuous)
    (fun x => (a.proj (E.proj x)).symm)

/-- The band component relative to the section. -/
def coord : E.carrier → A := a.exists_coord.choose

theorem continuous_coord : Continuous a.coord := a.exists_coord.choose_spec.1

theorem decompose (x : E.carrier) : E.incl (a.coord x) * a.s (E.proj x) = x :=
  (a.exists_coord.choose_spec.2 x).symm

theorem incl_coord (x : E.carrier) : E.incl (a.coord x) = x * (a.s (E.proj x))⁻¹ :=
  eq_mul_inv_of_mul_eq (a.decompose x)

theorem coord_incl (p : A) : a.coord (E.incl p) = p := by
  apply E.injective_incl
  rw [incl_coord, E.proj_incl, a.one, inv_one, mul_one]

private theorem factor_incl (σ τ : Γ) :
    E.incl (a.coord (a.s σ * a.s τ)) = a.s σ * a.s τ * (a.s (σ * τ))⁻¹ := by
  rw [incl_coord, map_mul, a.proj, a.proj]

/-- The normalized continuous factor set of a global section. -/
def factorSet : BandCocycle ι :=
  ⟨{ toFun := fun g => a.coord (a.s g.1 * a.s g.2)
     normalized := by
       apply E.injective_incl
       rw [factor_incl, one_mul, a.one, map_one, one_mul, inv_one, mul_one]
     cocycle := fun σ τ υ => by
       apply E.injective_incl
       have h := E.conj_incl (a.s σ) (a.coord (a.s τ * a.s υ))
       rw [a.proj] at h
       rw [mul_comm, map_mul, map_mul, ← h]
       simp only [factor_incl, mul_assoc]
       group },
    a.continuous_coord.comp
      ((a.continuous.comp continuous_fst).mul (a.continuous.comp continuous_snd))⟩

theorem incl_factorSet (σ τ : Γ) :
    E.incl (a.factorSet.val (σ, τ)) = a.s σ * a.s τ * (a.s (σ * τ))⁻¹ := a.factor_incl σ τ

theorem coord_mul (x y : E.carrier) : a.coord (x * y) =
    a.coord x * (E.proj x • a.coord y) * a.factorSet.val (E.proj x, E.proj y) := by
  apply E.injective_incl
  have h := E.conj_incl (a.s (E.proj x)) (a.coord y)
  rw [a.proj] at h
  rw [map_mul, map_mul, ← h, incl_factorSet, incl_coord, incl_coord, incl_coord, map_mul]
  group

theorem represents : E.Represents a.factorSet.toClass :=
  ⟨a.factorSet, a.s, rfl, a.continuous, a.proj, fun σ τ => (a.incl_factorSet σ τ).symm⟩

end GlobalSection

/-- The continuous degree-two class represented by a profinite extension. -/
def PExtension.toClass : BandH2 ι := (GlobalSection.ofExtension E).factorSet.toClass

theorem PExtension.represents_toClass : E.Represents E.toClass :=
  (GlobalSection.ofExtension E).represents

variable {E} {D : PExtension ι}

theorem PExtension.represents_iff {ξ : BandH2 ι} : E.Represents ξ ↔ E.toClass = ξ :=
  ⟨fun h => represents_unique E.represents_toClass h, fun h => h ▸ E.represents_toClass⟩

theorem GlobalSection.factorSet_toClass (a : GlobalSection E) :
    a.factorSet.toClass = E.toClass := (PExtension.represents_iff.mp a.represents).symm

theorem BandH2.toClass_extension (ξ : BandH2 ι) :
    ξ.extension.toClass = ξ := PExtension.represents_iff.mp ξ.represents

theorem PExtension.Iso.toClass_eq (e : Iso E D) : E.toClass = D.toClass := by
  obtain ⟨c, s, hc, hs, hp, h⟩ := E.represents_toClass
  symm
  apply PExtension.represents_iff.mp
  refine ⟨c, e.map ∘ s, hc, e.map.continuous.comp hs, fun σ => (e.proj_map _).trans (hp σ), ?_⟩
  intro σ τ
  rw [← e.map_incl, ← h, map_mul, map_mul, map_inv]
  rfl

theorem PExtension.toClass_eq_iff : E.toClass = D.toClass ↔ Nonempty (Iso E D) := by
  refine ⟨fun h => ?_, fun ⟨e⟩ => e.toClass_eq⟩
  exact (represents_iff.mpr h).nonempty_iso D.represents_toClass

end Langlands.Endoscopy.Rigid.Global
